import Tests.Web.Outbox
import Tests.Web.Viewer

/-! Pages that go on when the server is replaced by one with another build of the client. -/

open Web Collab

namespace WebTests

/-- What a page of an earlier build left for the next one, which has to read it. -/
def leftBefore : ByteArray := ⟨#[2, 1, 2, 112, 49, 1, 2, 100, 49, 172, 2, 4, 0, 0, 0, 0, 0, 128, 123, 64, 0, 0, 0, 0, 0, 224,
  133, 64, 0, 0, 0, 0, 0, 192, 130, 64, 1, 5, 115, 49, 32, 100, 49, 2, 1, 0, 0, 0, 0, 0, 0, 248, 63, 0, 0, 0, 0, 0, 0, 8, 64,
  0, 0, 0, 0, 0, 72, 147, 64, 2, 0, 0, 0, 0, 0, 0, 192, 114, 64, 0, 0, 0, 0, 0, 0, 232, 63]⟩

def renewalTests : Check Unit := do
  let old : Bookmark := (Wire.decode leftBefore).getD { theme := .system }
  expect "what an earlier build left can be read"
    (old.theme == .dark && old.tab == .pdf, old.project, old.doc, old.edits, old.made, old.selection, old.showsSide, old.zoom,
      [old.top, old.width, old.height, old.pdf.1, old.pdf.2, old.sideWidth, old.share])
    (true, some "p1", some "d1", some "s1 d1", 2, (300, 4), false, some 1.5, [440, 700, 600, 3, 1234, 300, 0.75])
  let later : Bookmark := (Wire.decode (leftBefore ++ ⟨#[1, 0, 1]⟩)).getD { theme := .system }
  expect "also where the keys were, as far as a later one could tell" (old.isElsewhere, later.isElsewhere) (false, true)

  let reading := ((openThesis.click "Theme: as on this computer").click "chapters").click "intro.tex" |>.settle
  let reading := (reading.press "ArrowDown").press "ArrowRight" { shift := true }
  let told := reading.update.reconnect
  check "a page of an old build does not go away under someone's hands" (told.says "Offline" && !told.isLeaving)
  let busy := told.press "ArrowRight" { shift := true }
  check "it waits for a pause" (busy.browser.timers.contains Alarm.reload.timer && !busy.browser.timers.contains Alarm.reconnect.timer)
  let leaving := busy.ring .reload
  check "and then loads itself again" leaving.isLeaving
  check "without asking whether it may" (!leaving.host.app.isNeeded)
  let renewed := leaving.renew.settle
  expect "the same file is open, with the caret where it was" renewed.text busy.text
  expect "and the same text selected" (renewed.workspace.source.spot.map (·.selection)) (busy.workspace.source.spot.map (·.selection))
  check "the colours stay" (renewed.host.app.settings.theme == .light)
  expect "the person hears why" renewed.notice "Typeproof was updated."
  expect "no mistakes when a page is loaded again" (leaving.browser.mistakes ++ renewed.browser.mistakes) #[]

  let far := openThesis.workspace
  let scrolled : Workspace := { far with
    showsSide := false, sideWidth := 300, share := 0.7, tab := .pdf
    source := { far.source with frame := { far.source.frame with top := 440, width := 700, height := 600 } }
    viewer := { far.viewer with zoom := .times 1.5, shown := seen 1234 736 900 } }
  let bookmark : Option Bookmark := Wire.decode (Wire.encode (Bookmark.ofWorkspace .dark scrolled none))
  let back := ((bookmark.getD { theme := .dark }).restore { project := far.project, user := "ada" })
  expect "what was scrolled, zoomed and moved comes along"
    (back.showsSide, back.sideWidth, back.share, back.tab == .pdf, back.source.left.map (·.top), back.viewer.place.2, back.viewer.zoom)
    (false, 300, 0.7, true, some 440, 1234, .times 1.5)

  let written := (openThesis.update.write "ab").reconnect.write "c"
  let leaving := written.ring .reload
  check "edits are in the storage before the page goes" (leaving.isLeaving && leaving.browser.stored.length == 1)
  expect "what is written too late does not show" (leaving.write "late").text ("abc|" ++ mainText)
  let coming := leaving.renew.serve.hear.serve.hear
  check "they are back before the server is" (coming.text == "abc|" ++ mainText && coming.workspace.connection == .connecting)
    fun _ => reprStr coming.text
  let next := (coming.write "d").settle
  expect "one can write on" (next.stored "d1", next.text) ("abcd" ++ mainText, "abcd|" ++ mainText)
  expect "nothing stays in the storage" next.rest.browser.stored.length 0
  expect "no mistakes when edits come along" (leaving.browser.mistakes ++ next.browser.mistakes) #[]
  let made := (((openThesis.click "New file").fill "Name" "one.tex").press "Enter").settle
  let made := ((made.update.write "x").reconnect.ring .reload).renew.settle
  let made := (((made.click "New file").fill "Name" "two.tex").press "Enter").settle
  check "new files get names of their own" (made.says "one.tex" && made.says "two.tex") fun _ => made.words
  let others := (written.remote "grace" "d1" [.insert "G"]).ring .reload |>.renew.settle
  expect "edits of others move the caret" (others.stored "d1", others.text) ("Gabc" ++ mainText, "Gabc|" ++ mainText)
  let slow := ({ leaving.renew with outgoing := [] }.ring .reconnect).settle
  expect "if the storage is slow, the file opens without them, and they still arrive"
    (slow.stored "d1", slow.text.replace "|" "", slow.browser.stored.length) ("abc" ++ mainText, "abc" ++ mainText, 0)
  let gone := { leaving with backend := { leaving.backend with tree := (leaving.backend.tree.change (.delete "d1")).getD ∅ } }
  check "a file that is gone by then comes back to the person" (gone.renew.settle.says "could not be saved")

  let stuck := (leaving.renew (isKept := true)).settle
  check "a page that comes back as it was does not load itself again" (!stuck.isLeaving &&
    !stuck.browser.timers.contains Alarm.reload.timer && !stuck.browser.timers.contains Alarm.reconnect.timer)
  check "but says so" (stuck.says staleWords)
  let writing := (stuck.write "d").rest
  expect "it can still be written in" (writing.text, writing.browser.stored.length) ("abcd|" ++ mainText, 1)
  let again := ((writing.click "Reload").renew (isKept := true)).settle
  check "the person can try, also in vain" (again.says staleWords && again.text == "abcd|" ++ mainText)
  let freed := ((again.click "Reload").renew).settle
  expect "until it helps" (freed.stored "d1", freed.text, freed.says staleWords) ("abcd" ++ mainText, "abcd|" ++ mainText, false)
  let twice := freed.update.reconnect.ring .reload
  check "the next build is taken without help" twice.isLeaving
  let restored := { stuck with backend := { stuck.backend with build := stuck.build } }
  let restored := (restored.click "Try now").settle
  check "or the old one comes back" (restored.says "Saved" && !restored.says staleWords && restored.stored "d1" == "abc" ++ mainText)

  let old := (Session.start { thesis with user := some "ada" }).settle.update
  let opened := (old.click "Thesis").settle
  check "an old page that opens a project loads itself again at once" opened.isLeaving
  let opened := opened.renew.settle
  check "with that project" (opened.workspace.project.name == "Thesis" && !opened.text.isEmpty)
  let left := ((openThesis.cut.write "ab").click "Typeproof, all projects").settle.mend.update
  let left := (left.ring .resend).settle.ring .reload |>.renew.settle
  expect "edits from a project that was left go out after that" (left.stored "d1", left.browser.stored.length) ("ab" ++ mainText, 0)

  let composing (session : Session) (kind : EventKind) (value : String) : Session :=
    session.dispatch kind (session.browser.focused.getD 0) (.edit { value, selectionStart := value.length, selectionStop := value.length })
  let held := (((composing openThesis .compositionStart "").update.reconnect.ring .reload))
  check "a word that is being composed is waited for" (!held.isLeaving && held.browser.timers.contains Alarm.reload.timer)
  check "until it is there" ((composing held .compositionEnd "é").ring .reload).isLeaving
  let without := (openThesis.write "ab").announce (.snapshot "d1" 7 "Shorter." [])
  let refused := ({ without with outgoing := [] }.settle.update.reconnect.ring .reload)
  check "and so are edits that the person has to decide about" (!refused.isLeaving && refused.says "could not be saved")
  check "once that is done the page goes" ((refused.click "Discard them").ring .reload).isLeaving

  let staying := (leaving.ring .reload).write "d"
  expect "if the browser does not load the page, it goes on" (staying.text, staying.says staleWords) ("abcd|" ++ mainText, true)

  let here := (Session.start { thesis with user := some "ada" } "#p1" (utcOffset := -300)).settle.click "Compile" |>.settle
  expect "a document is dated by the clock here" here.backend.offsets.eraseDups [some (-300)]
  let there := ((here.happen (.environment (Session.environment (utcOffset := 540)))).click "Compile").settle
  expect "also after a journey" there.backend.offsets.head? (some (some 540))

end WebTests
