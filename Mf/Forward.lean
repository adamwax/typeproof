import Mf.Memory

/-!
# Procedures used before they are defined

Metafont's procedures call each other in circles: reporting an error can read a token, and reading a token can report an
error. Where such a circle crosses modules, the procedure is declared here under a linker name, and the module that
defines it exports `…Impl` under the same name. `mf.web` does the same with `forward`.
-/

namespace Mf

open Tex

set_option compiler.ignoreBorrowAnnotation true in
/-- §89. Stops because the capacity called `what` is only `n`. -/
@[extern "leanmf_overflow"] opaque overflow (what : String) (n : Int32) : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §635. Prints where the scanner is. -/
@[extern "leanmf_show_context"] opaque showContext : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §654. Enters a new level of input from the terminal or a file. -/
@[extern "leanmf_begin_file_reading"] opaque beginFileReading : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §656. Leaves the exhausted levels of terminal input. -/
@[extern "leanmf_clear_for_error_prompt"] opaque clearForErrorPrompt : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §667. Reads a token without expanding it. -/
@[extern "leanmf_get_next"] opaque getNext : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §788. Opens the transcript file. -/
@[extern "leanmf_open_log_file"] opaque openLogFile : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §801. Prints the value of the capsule `p`, or with 0 the current expression; `verbosity` tells how much of it. -/
@[extern "leanmf_print_exp"] opaque printExp (p : Pointer) (verbosity : Int32) : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §809. Frees what the value `p` consists of, and makes it undefined. -/
@[extern "leanmf_recycle_value"] opaque recycleValue (p : Pointer) : Proc Unit

set_option compiler.ignoreBorrowAnnotation true in
/-- §820. Reports an error before the current token, and reads that token again. -/
@[extern "leanmf_put_get_error"] opaque putGetError : Proc Unit

set_option compiler.ignoreBorrowAnnotation true in
/-- §718. Reads the next token, after expanding what can be expanded. -/
@[extern "leanmf_get_x_next"] opaque getXNext : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §823. Reads a primary expression, whose first token is the current one. All of these procedures leave the token after the
expression in `curCmd`, and its value in `curExp`. -/
@[extern "leanmf_scan_primary"] opaque scanPrimary : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §860. Reads a suffix. -/
@[extern "leanmf_scan_suffix"] opaque scanSuffix : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §862 -/
@[extern "leanmf_scan_secondary"] opaque scanSecondary : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §864 -/
@[extern "leanmf_scan_tertiary"] opaque scanTertiary : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §868 -/
@[extern "leanmf_scan_expression"] opaque scanExpression : Proc Unit
set_option compiler.ignoreBorrowAnnotation true in
/-- §989. Reads and does a statement. -/
@[extern "leanmf_do_statement"] opaque doStatement : Proc Unit

end Mf
