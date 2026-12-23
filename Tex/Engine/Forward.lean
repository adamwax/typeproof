import Tex.Engine.Memory

/-!
# Procedures used before they are defined

TeX's procedures call each other in circles: reporting an error can read a token, and reading a token can report an
error. Where such a circle crosses modules, the procedure is declared here under a linker name, and the module that
defines it exports `…Impl` under the same name. `tex.web` does the same with `forward`.
-/

namespace Tex.Engine

set_option compiler.ignoreBorrowAnnotation true in
/-- §94. Stops because the capacity called `what` is only `n`. -/
@[extern "leantex_overflow"] opaque overflow (what : String) (n : Int32) : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §365. Reads a token without expanding it. -/
@[extern "leantex_get_token"] opaque getToken : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §311. Prints where the scanner is. -/
@[extern "leantex_show_context"] opaque showContext : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §328. Enters a new level of input from the terminal or a file. -/
@[extern "leantex_begin_file_reading"] opaque beginFileReading : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §330. Leaves the exhausted levels of terminal input. -/
@[extern "leantex_clear_for_error_prompt"] opaque clearForErrorPrompt : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §1284. Prints the `\errhelp` tokens. -/
@[extern "leantex_give_err_help"] opaque giveErrHelp : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §534. Opens the transcript file. -/
@[extern "leantex_open_log_file"] opaque openLogFile : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §366. Expands the current token, which must be expandable. -/
@[extern "leantex_expand"] opaque expand : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §424. Fetches the value of an operand that e-TeX or pdfTeX adds to `lastItemCmd`. Glue comes with a reference. -/
@[extern "leantex_fetch_new_item"] opaque fetchNewItem (m : Int32) : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- Reads a glyph of OpenType font `f`. -/
@[extern "leantex_scan_glyph"] opaque scanGlyph (f : Int32) : Proc Unit

end Tex.Engine
