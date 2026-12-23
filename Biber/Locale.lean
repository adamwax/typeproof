import Biber.Collation

/-!
# Languages

A document names its language in the words of babel and polyglossia, such as `british`. Texts are sorted by locale, such as
`en-GB`.
-/

namespace Biber.Locale

/-- The languages of each locale. -/
private def table : String :=
  "af-ZA=afrikaans am-ET=amharic ar-001=arabic ast-ES=asturian bg-BG=bulgarian bn-BD=bengali bo-CN=tibetan br-FR=breton \
   ca-AD=catalan cop=coptic cs-CZ=czech cy-GB=welsh da-DK=danish de-AT=austrian,naustrian de-CH=nswissgerman,swiss,swissgerman \
   de-DE=german,germanb,ngerman dsb-DE=lowersorbian,lsorbian dv-MV=divehi el-GR=greek,polutonikogreek en-AU=australian \
   en-CA=canadian en-GB=british,UKenglish en-NZ=newzealand en-US=american,english,USenglish eo-001=esperanto es-ES=spanish \
   et-EE=estonian eu-ES=basque fa-IR=farsi fi-FI=finnish fr-CA=acadian,canadien fr-FR=francais,french fur-IT=friulan \
   fy-NL=westernfrisian ga-IE=irish gd-GB=scottish gl-ES=galician ha-NG=nko he-IL=hebrew hi-IN=hindi hr-HR=croatian \
   hsb-DE=uppersorbian,usorbian hu-HU=magyar hy-AM=armenian ia-FR=interlingua id-ID=bahasa,bahasai,bahasam,indon,malay,meyalu \
   is-IS=icelandic it-IT=italian ja-JP=japanese kn-IN=kannada la-Latn=latin lo-LA=lao lt-LT=lithuanian lv-LV=latvian \
   ml-IN=malayalam mn-Cyrl=mongolian mr-IN=marathi nb-NO=norsk nl-NL=dutch nn-NO=norwegian,nynorsk oc-FR=occitan pl-PL=polish \
   pms-IT=piedmontese pny=pinyin pt-BR=brazil,brazilian pt-PT=portuges,portuguese rm-CH=romansh ro-RO=romanian ru-RU=russian \
   sa-IN=sanskrit se-NO=samin sk-SK=slovak sl-SI=slovene,slovenian sq-AL=albanian sr-Cyrl=serbianc sr-Latn=serbian \
   sv-SE=swedish syc=syriac ta-IN=tamil te-IN=telugu th-TH=thai,thaicjk tk-TM=turkmen tr-TR=turkish uk-UA=ukrainian ur-IN=urdu \
   vi-VN=vietnamese"

private def locales : Thunk (Std.HashMap String String) := Thunk.mk fun _ =>
  (table.splitOn " ").foldl (init := {}) fun locales line =>
    match line.splitOn "=" with
    | [locale, languages] => (languages.splitOn ",").foldl (·.insert · locale) locales
    | _ => locales

/-- The locale of a language. A name that no language has counts as a locale itself. -/
def ofLanguage (name : String) : String :=
  locales.get.getD name name

/-- Other names for the orders that a language has besides its usual one. -/
private def variant (name : String) : String :=
  match name with
  | "phone" | "phonebk" => "phonebook"
  | "trad" => "traditional"
  | "reform" => "reformed"
  | "dict" => "dictionary"
  | "big5" => "big5han"
  | "gb2312" => "gb2312han"
  | _ => name

/-- The orders that a country or a script and a variant can mean, the best one first. -/
private def orders (language : String) : List String → List String
  | place :: kind :: _ => [s!"{language}_{place}_{variant kind}", s!"{language}__{variant kind}", s!"{language}_{place}"]
  | [place] => [s!"{language}__{variant place}", s!"{language}_{place}"]
  | [] => []

/-- What a locale changes in the default order of texts, if there is anything. After the language, its name can have a script, a
country, and a variant, as in `zh-Hans-CN-pinyin` or `de-DE-phonebook`. -/
def tailoring? (locale : String) : Option Collation.Tailoring :=
  match (Unicode.lowerCase (locale.replace "-" "_")).splitOn "_" with
  | [] => none
  | language :: parts =>
    let hasScript := parts.head?.any fun part => part.length == 4 && part.all (·.isAlpha)
    Collation.tailoring? ((if hasScript then orders language parts.tail else []) ++ orders language parts ++ [language])

end Biber.Locale
