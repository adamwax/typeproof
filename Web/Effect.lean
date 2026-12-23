import Collab.Account
import Web.Command
import Web.Settings
import Web.Unsent

/-! What an update asks for besides a new page. -/

namespace Web

open Collab

/-- A request to the server that is not sent through the socket. -/
inductive Request where
  /-- Reads who is signed in, and their projects. `changes` is how many of those this page had changed when it asked. -/
  | readAccount (changes : Nat := 0)
  | register (credentials : Credentials)
  | signIn (credentials : Credentials)
  | signOut
  /-- Ends every login of this account except the one here. -/
  | signOutOthers
  | changePassword (change : PasswordChange)
  | readGitPasswords
  /-- Makes a password for Git with this name. The answer is the password, and what the list says about it. -/
  | makeGitPassword (name : String)
  | removeGitPassword (id : String)
  /-- Reads what a new project can start with. -/
  | readTemplates
  /-- Makes a project from a template. Without one, it is empty. -/
  | createProject (name : String) (template : Option Template)
  /-- Makes a project from a zip of its files. -/
  | importZip (name : String) (zip : File)
  | deleteProject (project : ProjectId)
  | renameProject (project : ProjectId) (name : String)
  /-- Makes a project from the files of another one. -/
  | copyProject (project : ProjectId) (name : String)
  | readMembers (project : ProjectId)
  | setRole (project : ProjectId) (user : UserId) (role : Role)
  | removeMember (project : ProjectId) (user : UserId)
  | readLinks (project : ProjectId)
  /-- Turns the link on that gives this role. The answer is the link. -/
  | makeLink (project : ProjectId) (role : Role)
  | removeLink (project : ProjectId) (role : Role)
  /-- Opens a link, by the secret in it. The answer is the project. -/
  | join (secret : String)
  /-- Its name can be a path. The server makes the folders on the way that are not there yet. -/
  | upload (project : ProjectId) (parent : Option DocId) (file : File)
  /-- Puts a file of this computer in the place of one in the project. The answer is the file that has the content then, which is
  still the same one if both are texts, and what people should know about it. -/
  | replace (project : ProjectId) (doc : DocId) (file : File)
  /-- Makes `main.tex`, the first file of a project. -/
  | start (project : ProjectId) (source : String)
  | readPdf (project : ProjectId) (address : String)
  /-- Reads where everything in a PDF comes from in the source. `address` is that of the PDF. -/
  | readPlaces (project : ProjectId) (address : String)
  /-- Reads a file without opening it. -/
  | readSource (project : ProjectId) (doc : DocId)
  /-- Reads the commands that the document had when it was last compiled. -/
  | readCommands (project : ProjectId) (address : String)
deriving Inhabited

namespace Request

/-- Escapes everything that may not stand on its own in a path or a query. -/
def escape (text : String) : String :=
  text.toUTF8.foldl (init := "") fun out byte =>
    let c := Char.ofNat byte.toNat
    if byte < 128 && (c.isAlphanum || c == '-' || c == '.' || c == '_' || c == '~') then
      out.push c
    else
      let digit (value : UInt8) : Char := Nat.digitChar value.toNat
      ((out.push '%').push (digit (byte / 16))).push (digit (byte % 16))

def project (id : ProjectId) : String := s!"/api/projects/{escape id}"

def file (id : ProjectId) (doc : DocId) : String := s!"{project id}/files/{escape doc}"

/-- Where all files of a project can be had as a zip. -/
def zip (id : ProjectId) : String := s!"{project id}/zip"

/-- The method, the address, and the body of a request. -/
def parts : Request → String × String × Body
  | .readAccount _ => ("GET", "/api/account", .none)
  | .register credentials => ("POST", "/api/register", .bytes (encode credentials))
  | .signIn credentials => ("POST", "/api/login", .bytes (encode credentials))
  | .signOut => ("POST", "/api/logout", .none)
  | .signOutOthers => ("POST", "/api/logout/others", .none)
  | .changePassword change => ("PUT", "/api/password", .bytes (encode change))
  | .readGitPasswords => ("GET", "/api/git-passwords", .none)
  | .makeGitPassword name => ("POST", "/api/git-passwords", .bytes (encode name))
  | .removeGitPassword id => ("DELETE", s!"/api/git-passwords/{escape id}", .none)
  | .readTemplates => ("GET", "/api/templates", .none)
  | .createProject name none => ("POST", "/api/projects", .bytes (encode name))
  | .createProject name (some template) => ("POST", s!"/api/projects/templates/{escape template.id}", .bytes (encode name))
  | .importZip name zip => ("POST", s!"/api/projects/zip?name={escape name}", .file zip.id)
  | .deleteProject id => ("DELETE", project id, .none)
  | .renameProject id name => ("PUT", s!"{project id}/name", .bytes (encode name))
  | .copyProject id name => ("POST", s!"{project id}/copy", .bytes (encode name))
  | .readMembers id => ("GET", s!"{project id}/members", .none)
  | .setRole id user role => ("PUT", s!"{project id}/members/{escape user}", .bytes (encode role))
  | .removeMember id user => ("DELETE", s!"{project id}/members/{escape user}", .none)
  | .readLinks id => ("GET", s!"{project id}/links", .none)
  | .makeLink id role => ("POST", s!"{project id}/links/{role.name}", .none)
  | .removeLink id role => ("DELETE", s!"{project id}/links/{role.name}", .none)
  | .join secret => ("POST", "/api/join", .bytes (encode secret))
  | .upload id parent file =>
    let folder := (parent.map fun folder => s!"&parent={escape folder}").getD ""
    ("POST", s!"{project id}/files?name={escape file.name}{folder}", if file.isFolder then .none else .file file.id)
  | .replace id doc { id := content, .. } => ("PUT", file id doc, .file content)
  | .start id source => ("POST", s!"{project id}/files?name=main.tex", .bytes source.toUTF8)
  | .readPdf _ address | .readCommands _ address => ("GET", address, .none)
  | .readPlaces _ address => ("GET", (address.dropSuffix ".pdf").copy ++ ".sources", .none)
  | .readSource id doc => ("GET", file id doc, .none)

/-- The file that somebody uploads with a request. -/
def uploaded? : Request → Option File
  | .upload _ _ file | .replace _ _ file => some file
  | _ => none

/-- The project that a request is about. -/
def project? : Request → Option ProjectId
  | .deleteProject id | .renameProject id _ | .copyProject id _ | .readMembers id | .setRole id _ _ | .removeMember id _
  | .readLinks id | .makeLink id _ | .removeLink id _ | .upload id .. | .replace id .. | .start id _ | .readPdf id _ | .readPlaces id _
  | .readSource id _
  | .readCommands id _ => some id
  | _ => none

end Request

namespace Response

def succeeded (response : Response) : Bool := 200 ≤ response.status && response.status < 300

/-- What the server said when it refused, in its own words. -/
def reason (response : Response) : String :=
  match (String.fromUTF8? response.body).map (·.trimAscii.copy) with
  | none | some "" => "The server could not do that."
  | some text => text

/-- Reads what a successful answer holds. -/
def content {α : Type} [Codec α] (response : Response) : Option α :=
  if response.succeeded then decode response.body else none

/-- Stands for an answer that never came. -/
def missing : Response :=
  { status := 0, headers := #[], body := "The server cannot be reached.".toUTF8 }

end Response

/-- Something that comes up after a while. Setting an alarm again starts its wait over. -/
inductive Alarm where
  | reconnect
  | closeNotice
  | keepScrolling
  /-- Comes when a search in the PDF can go on. -/
  | lookOn
  /-- Comes when the others have to hear where the person has gone. -/
  | sendPlace
  /-- Comes when something that was dragged here has gone elsewhere. -/
  | endDrag
  /-- Comes when the versions on screen have to take in what someone edited. -/
  | refreshVersions
  /-- Comes when the server has not said anything for a while. -/
  | silence
  /-- Comes when the browser's storage has to take in what the server has not confirmed. -/
  | storeEdits
  /-- Comes when edits from another project or page can be sent again, or have been on their way for too
  long. -/
  | resend
  /-- Comes when the page can load itself again, or should have by now. -/
  | reload
  /-- Comes when the server can be asked again for what the files have to offer. -/
  | readIndex
  /-- Comes when a finger has rested on some text, or when no other tap has followed the last one. -/
  | finger
  /-- Comes when the words around what is in view are to be looked at. -/
  | checkWords
  /-- Comes when a newer page of the PDF has waited long enough for the ones beside it. -/
  | placePages
  /-- Comes when the server can be asked again to save what it could not save before. -/
  | sendAgain
  /-- Comes when somebody who wants to leave a project has waited long enough for the server. -/
  | depart
  /-- Comes when the browser has opened its menu. -/
  | menu
  /-- Comes when the browser has to take in where somebody has gone in a project. -/
  | remember
deriving BEq, DecidableEq, Hashable, Repr, Inhabited

namespace Alarm

/-- How long after the last sign of something being dragged over a place it counts as gone. Browsers
give such a sign several times a second, also when the pointer rests. -/
def dragPause : Nat := 700

/-- How long an edit waits until the browser's storage gets it. The server may confirm it in the meantime, and more edits can come.
Without a connection the first one does not wait. -/
def storePause : Nat := 500

/-- The time before the next attempt to reach the server, or to have it save something, after some that failed. It grows up to half
a minute. -/
def pauseAfter (tries : Nat) : Nat := min 30000 (1000 * 2 ^ min tries 5)

/-- How long the server can be silent before the client asks whether it is still there. -/
def quietTime : Nat := 15000

/-- How long the server has for an answer to that. -/
def answerTime : Nat := 10000

/-- How long a connection can be silent before it counts as lost. -/
def longestSilence : Nat := quietTime + answerTime

/-- How long someone has to pause before the page loads itself again. -/
def workPause : Nat := 2000

/-- How long somebody who leaves a project waits at most until the server has done what they have decided there. -/
def partingTime : Nat := 2000

/-- How long it takes at most until the browser remembers where somebody has gone in a project. When they leave, that does not wait. -/
def visitPause : Nat := 5000

/-- How long someone has to pause before the server is asked for what they wrote that can be offered. -/
def indexPause : Nat := 2000

/-- How long words can wait until their spelling is looked at. -/
def wordPause : Nat := 300

/-- How long a browser can take to see what is under the pointer before it opens its menu. -/
def menuPause : Nat := 100

/-- How long the browser has to load the page again. -/
def loadTime : Nat := 10000

/-- How long a newer page of the PDF can wait for the ones beside it. It may have the letter that somebody has just typed. -/
def pagePause : Nat := 100

/-- How long the browser's storage has to hand over what an earlier page left. -/
def handover : Nat := 1000

end Alarm

/-- What a connection to the server is for. -/
inductive Line where
  /-- The project that is open. -/
  | project
  /-- Edits that were not sent while their project was open. -/
  | outbox
deriving BEq, Repr, Inhabited

/-- Elements go by the name they are `known` by. -/
inductive Effect where
  | send (message : ClientMessage) (line : Line := .project)
  | openSocket (line : Line)
  | closeSocket (line : Line)
  | ask (request : Request)
  | setAlarm (alarm : Alarm) (milliseconds : Nat)
  | stopAlarm (alarm : Alarm)
  | focus (name : String)
  /-- Focuses a place to write, unless people point with a finger. That would bring up the keyboard on the screen, which is
  left to a tap. -/
  | focusUnlessTouch (name : String)
  /-- Gives the focus back to what people wrote or read in last, if that is still on the page, or else to this. As above, a
  finger is left alone. -/
  | returnFocus (name : String)
  /-- Focuses the text for someone who has tapped on it, which brings up the keyboard on the screen. -/
  | openKeyboard
  | closeKeyboard
  /-- Selects text in a field, after its value is up to date. -/
  | select (name : String) (start stop : Nat)
  | scroll (name : String) (left top : Float)
  /-- Scrolls on from where the browser has the element now. -/
  | scrollBy (name : String) (left top : Float)
  /-- Scrolls as little as it takes to show an element. -/
  | reveal (name : String)
  /-- The same for whatever has the focus. -/
  | revealFocus
  /-- Sends the rest of a drag to this element, wherever the pointer goes. -/
  | capture (name : String) (pointer : Int)
  | copy (text : String)
  /-- Asks for the text in the clipboard. -/
  | readClipboard
  /-- Saves a text as a file on the person's computer. -/
  | download (name text : String)
  /-- Lets go of a file that was picked and is not wanted any more. -/
  | forgetFile (file : FileId)
  /-- Asks what is in a folder. The app hears of that. -/
  | readFolder (folder : FileId)
  | preventDefault
  /-- Keeps the event from the elements around the one it came to. -/
  | stopPropagation
  /-- Tells the person something in passing. -/
  | notify (text : String)
  /-- Asks what the clocks show now, and what they showed at these times. -/
  | readClock (times : Array Time)
  /-- Keeps edits in the browser's storage, where the next page finds them if this one goes away. The app hears when that is done. -/
  | store (edits : Unsent)
  /-- Takes the edits with this key out of the browser's storage. The app hears of that, too. -/
  | unstore (key : String)
  /-- Asks for the edits that pages of this browser stored before they went away. -/
  | inherit
  /-- Loads the page again once the browser's storage has every edit it was given. The next page gets the note. -/
  | reload (note : ByteArray)
  /-- Tells the person that the server did not take some edits, and why. Without a reason it has another text than the one that they
  belong to. If that `goesOn`, the person knows it already, and has written more since. -/
  | refuse (edits : Unsent) (reason : Option String) (goesOn : Bool := false)
  | keep (settings : Settings)
  /-- Has the browser remember a visit to a project under a name: for the next page that opens it, and as long as it `isOpen`, for this
  window when it is loaded again. -/
  | remember (name : String) (visit : ByteArray) (isOpen : Bool)
  /-- Asks for the last visit under a name. The app hears of it before anything else happens. -/
  | remind (name : String)
  /-- Has the browser forget every visit whose name starts like this. -/
  | forgetVisits (start : String)
deriving Inhabited

/-- Changes a model and collects the effects that go with it. -/
abbrev Act (σ : Type) := StateT σ (StateM (Array Effect))

def cause {σ : Type} (effect : Effect) : Act σ Unit :=
  fun model effects => (((), model), effects.push effect)

/-- Runs an action on a part of a model. -/
def within {σ τ α : Type} (part : σ → τ) (replace : σ → τ → σ) (action : Act τ α) : Act σ α :=
  fun whole effects =>
    let ((result, changed), effects) := action (part whole) effects
    ((result, replace whole changed), effects)

end Web
