import Latex.MagicComments
import Std.Data.HashMap

/-! What people, `babel` and `polyglossia` call languages, and what their dictionaries are called. -/

namespace Latex

/-- What each dictionary is called, what people call its language, and what the packages call it. `en` stands for the American and
the British one together. -/
private def languages : List (String × String × String) := [
  ("af_ZA", "Afrikaans", "afrikaans"), ("sq_AL", "Albanian", "albanian"),
  ("en_US", "American English", "american USenglish usenglish"), ("ar", "Arabic", "arabic"),
  ("en_AU", "Australian English", "australian"), ("de_AT", "Austrian German", "austrian naustrian"),
  ("be_BY", "Belarusian", "belarusian"), ("bs_BA", "Bosnian", "bosnian"), ("pt_BR", "Brazilian Portuguese", "brazilian brazil"),
  ("br_FR", "Breton", "breton"), ("en_GB", "British English", "british UKenglish ukenglish newzealand"),
  ("bg_BG", "Bulgarian", "bulgarian"), ("en_CA", "Canadian English", "canadian"), ("ca_ES", "Catalan", "catalan"),
  ("hr_HR", "Croatian", "croatian"), ("cs_CZ", "Czech", "czech"), ("da_DK", "Danish", "danish"), ("nl_NL", "Dutch", "dutch"),
  ("en", "English", "english"), ("eo", "Esperanto", "esperanto"), ("et_EE", "Estonian", "estonian"),
  ("fr_FR", "French", "french francais frenchb"), ("gl_ES", "Galician", "galician"), ("de_DE", "German", "german ngerman germanb ngermanb"),
  ("el_GR", "Greek", "greek polutonikogreek"), ("he_IL", "Hebrew", "hebrew"), ("hi_IN", "Hindi", "hindi"), ("hu_HU", "Hungarian", "hungarian magyar"),
  ("is_IS", "Icelandic", "icelandic"), ("id_ID", "Indonesian", "indonesian bahasa bahasai indon"), ("it_IT", "Italian", "italian"),
  ("lv_LV", "Latvian", "latvian"), ("lt_LT", "Lithuanian", "lithuanian"), ("es_MX", "Mexican Spanish", "mexican"),
  ("nb_NO", "Norwegian (Bokmål)", "norsk norwegian bokmal"), ("nn_NO", "Norwegian (Nynorsk)", "nynorsk"),
  ("oc_FR", "Occitan", "occitan"), ("fa_IR", "Persian", "persian farsi"), ("pl_PL", "Polish", "polish"),
  ("pt_PT", "Portuguese", "portuguese portuges"), ("ro_RO", "Romanian", "romanian"), ("ru_RU", "Russian", "russian"),
  ("gd_GB", "Scottish Gaelic", "scottish"), ("sr", "Serbian (Cyrillic)", "serbianc"), ("sr_Latn", "Serbian (Latin)", "serbian"),
  ("sk_SK", "Slovak", "slovak"), ("sl_SI", "Slovenian", "slovene slovenian"), ("es_ES", "Spanish", "spanish"),
  ("sv_SE", "Swedish", "swedish"), ("de_CH", "Swiss German", "swissgerman nswissgerman"), ("tr_TR", "Turkish", "turkish"),
  ("uk_UA", "Ukrainian", "ukrainian"), ("vi_VN", "Vietnamese", "vietnamese")]

/-- Languages for which there is no dictionary, or only that of another country. -/
private def others : List (String × String) := [
  ("eu_ES", "basque"), ("fr_CA", "acadian canadien"), ("fi_FI", "finnish"), ("ga_IE", "irish"), ("la", "latin"),
  ("mk_MK", "macedonian"), ("ms_MY", "malay bahasam"), ("th_TH", "thai"), ("cy_GB", "welsh")]

private def dictionaries : Std.HashMap String String :=
  let all : List (String × String) := languages.map (fun (dictionary, _, names) => (dictionary, names)) ++ others
  .ofList (all.flatMap fun (dictionary, names) => (names.splitOn " ").map (·, dictionary))

/-- The languages that people can choose from, by their names, each with its dictionary. -/
def choosable : Array (String × String) := (languages.map fun (dictionary, name, _) => (name, dictionary)).toArray

/-- What people call the language of a dictionary. If nobody knows that, it is what the dictionary is called. -/
def nameOf (dictionary : String) : String := ((languages.lookup dictionary).map (·.1)).getD dictionary

/-- The dictionary for a language, by what `babel` or `polyglossia` calls it. -/
def dictionary? (language : String) : Option String := dictionaries[language]?

/-- What a text is taken to be in if nothing says otherwise: any English. -/
def usualDictionary : String := "en"

/-- What a country's kind of a language is called that `polyglossia` knows as a variant of it. -/
private def variants : List (String × String) := [
  ("british", "en_GB"), ("uk", "en_GB"), ("american", "en_US"), ("us", "en_US"), ("usmax", "en_US"), ("canadian", "en_CA"),
  ("australian", "en_AU"), ("newzealand", "en_GB"), ("austrian", "de_AT"), ("swiss", "de_CH"), ("brazilian", "pt_BR"),
  ("mexican", "es_MX"), ("nynorsk", "nn_NO")]

/-- Options such as `variant = swiss, ngerman`, with the values of those that have one. -/
private def optionsIn (options : String) : List (String × String) :=
  (options.splitOn ",").map fun option =>
    let key := (option.takeWhile (· != '=')).copy
    (key.trimAscii.copy, (option.drop (key.length + 1)).trimAscii.copy)

/-- The dictionary for the main language among the options of `babel` or of a class. It is the last language, unless one of them
says that it is another one. -/
def mainLanguage? (options : String) : Option String :=
  let options := optionsIn options
  (options.lookup "main").bind dictionary? <|> (options.reverse.findSome? fun (name, _) => dictionary? name)

/-- The dictionary for a language of `polyglossia` with these options. -/
def variant? (language options : String) : Option String :=
  ((optionsIn options).lookup "variant").bind (variants.lookup ·) <|> dictionary? language

/-- The dictionary that a comment at the top of a file asks for, such as `% !TeX spellcheck = de_DE`. -/
def spellcheck? (text : String) : Option String :=
  (magicComment? text ["spellcheck"]).map fun name => (name.takeWhile (· != ' ')).copy.replace "-" "_"

end Latex
