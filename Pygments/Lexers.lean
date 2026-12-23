import Pygments.Lexers.Delphi
import Pygments.Lexers.Embedded
import Pygments.Lexers.HereDocument
import Pygments.Lexers.Indented
import Pygments.Lexers.Mixed
import Pygments.Lexers.NumberTheory
import Pygments.Lexers.Raku
import Pygments.Lexers.Refined
import Pygments.Lexers.RobotFramework
import Pygments.Lexers.Session
import Pygments.Lexers.Stateful
import Pygments.Lexers.XQuery

/-! # All lexers -/

namespace Pygments

/-- PHP starts after a tag, unless an option says that all of the text is PHP. -/
private def php : Lexer := fun options states =>
  tableLexer "PhpLexer" options (if options.isSet "startinline" then states ++ ["php"] else states)

/-- In some templates, Lasso is only what is between certain signs. -/
private def lasso : Lexer := fun options states =>
  tableLexer "LassoLexer" options (if options.isSet "requiredelimiters" then states ++ ["delimiters"] else states)

/-- The lexer with a name that Pygments has for it. -/
def lexer (name : String) : Lexer :=
  match name with
  | "ArturoLexer" => arturo
  | "AspectJLexer" => aspectJ
  | "BashSessionLexer" => bashSession
  | "BibTeXLexer" => bibTeX
  | "CheetahPythonLexer" => cheetahPython
  | "CrystalLexer" => crystal
  | "CsoundOrchestraLexer" => csound
  | "Dasm16Lexer" => dasm
  | "DelphiLexer" => delphi
  | "DylanConsoleLexer" => dylanSession
  | "ElixirConsoleLexer" => elixirSession
  | "ErlangShellLexer" => erlangSession
  | "FortranFixedLexer" => fixedFortran
  | "GAPConsoleLexer" => gapSession
  | "HamlLexer" | "PugLexer" | "SassLexer" | "ScamlLexer" | "SlimLexer" => indented name
  | "HaxeLexer" => haxe
  | "HttpLexer" => http
  | "Inform6Lexer" => inform
  | "Inform6TemplateLexer" => informTemplate
  | "JuliaConsoleLexer" => juliaSession
  | "LassoLexer" => lasso
  | "LilyPondLexer" => lilyPond
  | "LiterateAgdaLexer" => literate "AgdaLexer" (some .latex)
  | "LiterateCryptolLexer" => literate "CryptolLexer"
  | "LiterateHaskellLexer" => literate "HaskellLexer"
  | "LiterateIdrisLexer" => literate "IdrisLexer"
  | "LuaLexer" => lua
  | "LuauLexer" => luau
  | "MIMELexer" => mail
  | "MSDOSSessionLexer" => dosSession
  | "MakefileLexer" => makefile
  | "MapleLexer" => maple
  | "MarkdownLexer" => markdown
  | "MatlabSessionLexer" => matlabSession
  | "Modula2Lexer" => modula2
  | "MoonScriptLexer" => moonScript
  | "NodeConsoleLexer" => nodeSession
  | "Perl6Lexer" => raku
  | "PhpLexer" => php
  | "PlPgsqlLexer" | "PostgresLexer" | "PsqlRegexLexer" => postgres name
  | "PortugolLexer" => portugol
  | "PostgresConsoleLexer" => postgresSession
  | "PowerShellSessionLexer" => powerShellSession
  | "PsyshConsoleLexer" => phpSession
  | "PythonConsoleLexer" => pythonSession
  | "RConsoleLexer" => rSession
  | "RobotFrameworkLexer" => robotFramework
  | "RstLexer" => reStructuredText
  | "RubyConsoleLexer" => rubySession
  | "RubyLexer" => ruby
  | "SMLLexer" => sml
  | "SchemeLexer" => scheme name
  | "ShenLexer" => shen
  | "SlashLanguageLexer" => slash
  | "SlurmBashLexer" => slurm
  | "SnowballLexer" => snowball
  | "SqliteConsoleLexer" => sqliteSession
  | "TNTLexer" => numberTheory
  | "Tads3Lexer" => tads
  | "TcshSessionLexer" => tcshSession
  | "TerraformLexer" => terraform
  | "TiddlyWiki5Lexer" => tiddlyWiki
  | "UrbiscriptLexer" => urbiscript
  | "WikitextLexer" => wikitext
  | "XQueryLexer" => xQuery
  | "YamlLexer" => yaml
  | _ => tableLexer name

/-- Runs a lexer. Lexers can call others only so many times in each other, and then the text stays as it is. -/
private def runWithin : (depth : Nat) → Call → String → StateM Shared (Array Token)
  | 0, _, text => return #[{ start := 0, type := "Text", text }]
  | depth + 1, call, text => (lexer call.name call.options call.states text).run (runWithin depth)

/-- Finds the tokens in a text. -/
def run : Call → String → StateM Shared (Array Token) := runWithin 32

end Pygments
