import Tests.Web.Account
import Tests.Web.Asides
import Tests.Web.Backup
import Tests.Web.BibLog
import Tests.Web.BiberLog
import Tests.Web.Buffer
import Tests.Web.Client
import Tests.Web.Colours
import Tests.Web.Commenting
import Tests.Web.Completion
import Tests.Web.Count
import Tests.Web.Dom
import Tests.Web.Editor
import Tests.Web.Figure
import Tests.Web.Focus
import Tests.Web.Folders
import Tests.Web.Following
import Tests.Web.IndexLog
import Tests.Web.LargeImages
import Tests.Web.Lines
import Tests.Web.Menu
import Tests.Web.MissingFile
import Tests.Web.Others
import Tests.Web.Outbox
import Tests.Web.PageText
import Tests.Web.Pages
import Tests.Web.Palette
import Tests.Web.People
import Tests.Web.Places
import Tests.Web.Problems
import Tests.Web.Projects
import Tests.Web.Prose
import Tests.Web.References
import Tests.Web.Refusing
import Tests.Web.Renewal
import Tests.Web.Repainting
import Tests.Web.Replacing
import Tests.Web.Returning
import Tests.Web.Searching
import Tests.Web.Selecting
import Tests.Web.SignIn
import Tests.Web.Slot
import Tests.Web.Spelling
import Tests.Web.Storing
import Tests.Web.Suggesting
import Tests.Web.TexLog
import Tests.Web.Together
import Tests.Web.Touch
import Tests.Web.Versions
import Tests.Web.Viewer

open WebTests

def main (args : List String) : IO UInt32 := do
  let run : Check Unit := do
    bufferTests
    domTests
    layoutTests
    highlightTests
    proseTests
    linesTests
    actionTests
    slotTests
    togetherTests
    paletteTests
    texLogTests
    bibLogTests
    biberLogTests
    indexLogTests
    missingFileTests
    readingTests
    pointingTests
    viewerTests
    largeImageTests
    repaintingTests
    arrivingTests
    selectingTests
    searchingTests
    placesTests
    pagesTests
    problemsTests
    touchTests
    browserMenuTests
    referencesTests
    clientTests
    signUpTests
    projectListTests
    templateTests
    accountTests
    peopleTests
    followingTests
    othersTests
    colourTests
    completionTests
    countTests
    figureTests
    spellingTests
    commentingTests
    suggestingTests
    outboxTests
    storingTests
    refusingTests
    renewalTests
    focusingTests
    asideTests
    replacingTests
    folderTests
    returningTests
    momentTests
    changesTests
    versionTests
    restoringTests
    backupTests
    if args.contains "--timings" then
      bufferTimings
      linesTimings
  let (_, tally) ← run.run {}
  IO.println s!"{tally.passed} checks passed, {tally.failures.size} failed"
  return if tally.failures.isEmpty then 0 else 1
