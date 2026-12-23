import Packages.Installer
import Store.Disk
import Store.Hex
import Store.Notes
import Store.Sha256

/-!
# Dictionaries

LibreOffice has dictionaries for most languages, in Hunspell's format. Together they take more than 300 MB, so each is
downloaded when someone first writes in its language.
-/

namespace Packages

open System (FilePath)

/-- LibreOffice's dictionaries, as they were on 24 November 2026: the name of the language, the path without its extension, and
the SHA-256 hash of the affixes and the words, one after the other. The first one of a language is for the other countries, too. -/
private def libreOffice : List (String × String × String) := [
  ("af_ZA", "af_ZA/af_ZA", "22ae73263e3ad84712c46f44f7dbc0502d49c4fc67f29808be572114bf403f94"),
  ("an_ES", "an_ES/an_ES", "e484d8ce4eaf1f512c1085883def716e3b79a819f6aaafe781f0267568e66ea9"),
  ("ar", "ar/ar", "2c7897e51dd29f645fe92754bdc54882cf6cb4108c198311ac5d6bb44f51e1df"),
  ("as_IN", "as_IN/as_IN", "5ed8f62ba2bade012304926dfd04b4a57c3e766d50e23053740ea96c9596793f"),
  ("be_BY", "be_BY/be-official", "a24cff5b27e110fca22744f790766f7a333e6c13cfbe570349588720ad0ddee2"),
  ("bg_BG", "bg_BG/bg_BG", "860ae81526d3ac251e1c6f9815e86d04a2119b8bea59f027c4c9f8e46e30c03c"),
  ("bn_BD", "bn_BD/bn_BD", "48299f0ea5bab09a62e7a1219d57d7e46bf37df0da2fc28b323fab059aef20c1"),
  ("bo", "bo/bo", "7fe57dfc6fee30e580ad14d296a6b7b833a9a9c73479e55dcbdbfc815041862d"),
  ("br_FR", "br_FR/br_FR", "6c5c684cac1ec366ca88e35d3971374a350e31f8cd13f0d57fdb087b060719e6"),
  ("bs_BA", "bs_BA/bs_BA", "e98cf60a38c5e55c00d84da34934df51eb4f1c4cccd39c0a322986a7bb1a73b0"),
  ("ca_ES", "ca/dictionaries/ca", "0e0582fa74e9399de4a45369b0bca95c45e3dc1036ef730ac44ae458ffa4e408"),
  ("ca_ES_valencia", "ca/dictionaries/ca-valencia", "32f7355815e2b9123e467ec429027bfb2298a6bb008d200ef033708130d76905"),
  ("ckb", "ckb/dictionaries/ckb", "b60d254d1fb3a7a2ef8a6ea4fb8ada0c51b74ef15a6b9d2f035f0cb4121317b7"),
  ("cs_CZ", "cs_CZ/cs_CZ", "cf23cf886592cb4d83dbd17551b114c4749bb6a5bea777dea26b75659d700808"),
  ("da_DK", "da_DK/da_DK", "cd9e827da1e423df9bb1513ca6aca93327ba35b359831394e9dd43e1a1d0db3c"),
  ("de_DE", "de/de_DE_frami", "73c5196b5ae331bcba951cc01daf40554e72ee6325ec22d1076c646e07d075a2"),
  ("de_AT", "de/de_AT_frami", "de7f09a9b1723993d8aa9ee20d886ee32cb7c9505bad90b52a003c1765d97378"),
  ("de_CH", "de/de_CH_frami", "cf37a50703546c6f58f816fb0385a2d6e3d42f9c9445823bf6f0b4975fc9d8ce"),
  ("el_GR", "el_GR/el_GR", "fca5c24dd566ffdb34d965b00e623f6fa310c62dd4b36c05c1d87df8fd9fdefb"),
  ("en_US", "en/en_US", "3adba084840791bd1d4e58abdde4cd73bff6792454957edd40cbcc795716e8f8"),
  ("en_AU", "en/en_AU", "df2057d37ec178d010052985eac2c93e64f1eb0da1b6cfec7b610cf1b7b93e00"),
  ("en_CA", "en/en_CA", "f5effada537c283d416f7e378aae9061069882e915615d0a36fc43c7eb43fe5e"),
  ("en_GB", "en/en_GB", "5f19fb7af07050cadf82a7f6855a4a8587c47ce2d1e4badda6a877fe9a15cb50"),
  ("en_ZA", "en/en_ZA", "75db663c5161bf6c8e5897644675c5cd28dc998916f7537445baeb50495952fd"),
  ("eo", "eo/eo", "d4555346f3ae7c92a1d3faf4e60fb67ea8d062bf90f3e9fa73fb43a1296ffd45"),
  ("es_ES", "es/es_ES", "6b411f34a896f40c9a3790d61317c49a3fe7d65854b2b83deab204e75b62b222"),
  ("es_AR", "es/es_AR", "f47e7cbfef7dd7d1127413c34374c002493152af862cc4eb09b68e3cf1d11ef8"),
  ("es_BO", "es/es_BO", "0602b09b825bcf399672a3f7abf7a652ed552fcd95aae01be0315fa5ea115acc"),
  ("es_CL", "es/es_CL", "77b285cd9ff2f4c5658a35b7648b94feb108832318a575e36bbea7ea50c3f266"),
  ("es_CO", "es/es_CO", "49e38543b1e57d213f685e6883b3a436eaeb1c0a2f09f3b004651c4c1a6ffd90"),
  ("es_CR", "es/es_CR", "2e3da79ca0c75979eb06f0181a84339d1e217912d1fb1880b151fc5c99379fde"),
  ("es_CU", "es/es_CU", "7640703f10f1511f2f0f5f8109b50a112d7bbf98a379001c724dcc5c03377c53"),
  ("es_DO", "es/es_DO", "ae5432c1fc16df4e2d8f83d76d10ecab3f12274129cc46b87f789eb11f590203"),
  ("es_EC", "es/es_EC", "3fbca72ab1dd1b1540462057c0ec6c13341be8e9161d02234156ff5e458b2b24"),
  ("es_GQ", "es/es_GQ", "d68cedaaead4478ebc97deb8592086d780c4c34631530a7c486ae82acb89c046"),
  ("es_GT", "es/es_GT", "8a2c9f77b79b63987a72f648eae52b8d948d8e04264cad79d67e2e357113071b"),
  ("es_HN", "es/es_HN", "32f413e4ef8c6920c84adf423a44062cb5fa375740ffc364d7a3f812a9e93f06"),
  ("es_MX", "es/es_MX", "21b1bcde4a1523df2731389591a601b01d7ea13c5d2418efe71a6d51c5e07f7a"),
  ("es_NI", "es/es_NI", "86d4305088afb1d850df304aca26871765b103588c80739bca6fd9a821ac18f6"),
  ("es_PA", "es/es_PA", "f40601e755500d247048f54ba90376e6b266f20ad45465aa5509ef4c3fa39d63"),
  ("es_PE", "es/es_PE", "87ff9b265315073a6ead7ae453f9aee72fae0998a84fba2b9a6a274257b0d217"),
  ("es_PH", "es/es_PH", "e2482ac2b44d825e4fe75977fbfa66e599e965d0b4a2300cc7cbb5435b0b677d"),
  ("es_PR", "es/es_PR", "58cd6c6df84fa0369a359354e0217c31ba4d59c7923cab59bbee88f18c4613c9"),
  ("es_PY", "es/es_PY", "cc512ce86263bc7c74d81c852ffc6cec46ec14847b095a59381c16a85fbebd90"),
  ("es_SV", "es/es_SV", "a388dc30e65c1ef748c1c1d20572398a5888da0da6ecb9c4ea891530f6262b5c"),
  ("es_US", "es/es_US", "5d350c88043c7cab6e6b6440f1d09b17cbe0cf1f3b63248ef1ff5ba0ad7d199b"),
  ("es_UY", "es/es_UY", "67f458c2c88e6382a48636c735034a9eb250049bf3f5d381116005f78946b53a"),
  ("es_VE", "es/es_VE", "9810fb4494082426fcd893b19676b0418c57ae568b75a0d31d15d0707b08ea54"),
  ("et_EE", "et_EE/et_EE", "9f39f5f3e1a3593eb85ebee11988a905f1e0937d76d2a3f24571a29be3ddd42a"),
  ("fa_IR", "fa_IR/fa-IR", "518d9953bd2bc3e68f3c1619f856e606549701d835a327a33f703f2bc38656f1"),
  ("fr_FR", "fr_FR/dictionaries/fr", "05a104bc06b7c0d480925f668417536de4125ffb23045b283647587d8539dc78"),
  ("gd_GB", "gd_GB/gd_GB", "947a1c730255d45fe55e8b7d25a463f0fd2d493fcdc302bdf06cfc8a8107b382"),
  ("gl_ES", "gl/gl_ES", "bba7fc90a155d4bcda344ce6ad3ddeaef7cf36d8abe0ef4f929012c79209972d"),
  ("gu_IN", "gu_IN/gu_IN", "cd45183d69a3fea759ff0cac6e96c8234aa5710c8da01cd5757676afadae55cf"),
  ("gug", "gug/gug", "cbb412827fd139d0cf2ed75b2763ab8cc43ffa113ea35b34efa01163a127f5ad"),
  ("he_IL", "he_IL/he_IL", "47215f4d49ec9fd4e76849d0bbf39b7f644839199aa3ff1c994b5258f839ff06"),
  ("hi_IN", "hi_IN/hi_IN", "9f5095b94990d2dd72fc4f0bf2eabab984ea294a3a84dcaaedfaa6921213c687"),
  ("hr_HR", "hr_HR/hr_HR", "afbee20249c96b686041dfc46d2793c52dd6c0fe84b8ec584d077a95f4787359"),
  ("hu_HU", "hu_HU/hu_HU", "4fe9fbec91a156b790d7dc4ec392b57d76543a79b1972bd72d8483cbb5a81ea5"),
  ("id_ID", "id/id_ID", "54025a0159e7fc083c36c37233c77b9b5dd9949fedfa03146e11504034f1b795"),
  ("is_IS", "is/is", "be290a89bd0bf9604a3e24828879548e793c6c43a8ed21b877ff9cd86fa54d4f"),
  ("it_IT", "it_IT/it_IT", "83f2f550a41bdf110f837520a2c95ddd2a3ed8f625a27e7fa77f858690fe3cec"),
  ("kmr_Latn", "kmr_Latn/kmr_Latn", "c9ce40b0f145317892f0de6ad10e367fa658ccd3e3f4ec2bc164d827e71e187f"),
  ("kn_IN", "kn_IN/kn_IN", "fd4db125ec791bb6d9ac09f17fd7928c435ebe4b6a5215dc00402dd62183c7b7"),
  ("ko_KR", "ko_KR/ko_KR", "e363f65d86c4bbe05dd2b722a57ffd513d4d124dea9b3bc12348e8efd8df3d6a"),
  ("lij_IT", "lij_IT/lij_IT", "2e86b42444ac4003588974b645198e4c1d968af8a5963ba34918676d215dd8fd"),
  ("lo_LA", "lo_LA/lo_LA", "2f05d877a6f90f56e2dab98e20f7cc4abc00f826b82240804c684d581335041c"),
  ("lt_LT", "lt_LT/lt", "180a28e2c4d843527ed207aa5b693fbeabc2ecc0ca9fe402336ee73d722bd1e6"),
  ("lv_LV", "lv_LV/lv_LV", "1bff344830d61332e1b033fe9229e2c53ac1116e4122c9ab20471869b2377d80"),
  ("mn_MN", "mn_MN/mn_MN", "6fcb744a45250eadb4973f2c139f94082b8c4f814c4074ce48a245f8c07e55f7"),
  ("mr_IN", "mr_IN/mr_IN", "5177c3d5004d7249cac679a8e1347826a7593764b140aa46b7deea24188f9dd4"),
  ("nb_NO", "no/nb_NO", "20d0c66dc168491144a5e12476c839ff66754c9bcb1ce8a11d227c1ed3175f4d"),
  ("ne_NP", "ne_NP/ne_NP", "f7d3e1165eacd937919be7c6f667f44def9df05b499a1bec079f9d704ef22949"),
  ("nl_NL", "nl_NL/nl_NL", "99683d592c31fcc5e76942f51148998a2920004d2e730fb0828e8d4839915bb8"),
  ("nn_NO", "no/nn_NO", "24f9743a659b668b8b7ffae335f031f0752168990e5c73da1b32d0469f920e6b"),
  ("oc_FR", "oc_FR/oc_FR", "497d55f28a65d18472f4f8ab8c28b166e76d2f203682f1ca75750be2d3b934a6"),
  ("or_IN", "or_IN/or_IN", "c9ccdc85a62d1b7a29132d97adbefbee294b40451a0916f456a3cadebd1be8aa"),
  ("pa_IN", "pa_IN/pa_IN", "f08f8f6cf309a4dca094fb59b2ce80a530f0344565e506860c52d37fe5c1465a"),
  ("pl_PL", "pl_PL/pl_PL", "95231971c1a79985bbcfa3548923e96cf8d8ae78bdd849b1102f31219db5cba6"),
  ("pt_PT", "pt_PT/pt_PT", "7083bf1acb73aaa292da29e5cc8697a6f55c140530e5ea3cae8040da22691b2e"),
  ("pt_BR", "pt_BR/pt_BR", "5f3a4531b037a4651c502d6c728c01e9bc6802cd42c778003a75460eb0f7a79b"),
  ("ro_RO", "ro/ro_RO", "95d1c764950b902bebbc957a9c5b10474fc77f344827eeb583fa4f2e5dcea879"),
  ("ru_RU", "ru_RU/ru_RU", "bdc8c34f2f128aabfb1ea621b85d0041151c00f21d765326a6bc720c7fa68fe0"),
  ("sa_IN", "sa_IN/sa_IN", "2991ac5aa22194871527fcfb26aea29ce8e9d24ee633837eeee418f9d01a7375"),
  ("si_LK", "si_LK/si_LK", "f92bd14bfd2e03196a674ea10b1d9c2166e510d197ff7fa9dd59ff26a245fd5a"),
  ("sk_SK", "sk_SK/sk_SK", "9fc4f750b7a81e2c80832eeaa70fe5fa6a1e1cacdffaeb6287f9fd1f6d49668d"),
  ("sl_SI", "sl_SI/sl_SI", "f148bd9b35cc30f6c93718b01081f4f9368dad005a81056841fc9f31c5faaf50"),
  ("sq_AL", "sq_AL/sq_AL", "d1941c46a3498d8c550822a47c7bb99b33c8d123e815b91be52703905d3ab03e"),
  ("sr", "sr/sr", "2b0fd54b5fed758e8fb4538cf21141108132202b00487d22337951172e81c15e"),
  ("sr_Latn", "sr/sr-Latn", "9e717d7884f91c74e0b8982a206b7a3493e51e1a6ea5d7581bf56b0eac10af61"),
  ("sv_SE", "sv_SE/dictionaries/sv_SE", "5a82659cf32ba65f3528dea680144bd1c59f74414eca4b3909d7ec8814e023f3"),
  ("sv_FI", "sv_SE/dictionaries/sv_FI", "23b53e0724e02bb9b26c1799d67ebe6b399688fb17b1ea3768e895900cbe646c"),
  ("sw_TZ", "sw_TZ/sw_TZ", "a8c96b20ba38e3d4a527706caed7eed0bf693ef26edc7323c7a7695d71fcc9db"),
  ("ta_IN", "ta_IN/ta_IN", "12f8906f79b4c6150123100bd7c0163f9057ea04dd2e28e2d7047e68d9c19eb7"),
  ("te_IN", "te_IN/te_IN", "7d063f8c0fa55d5ce3916cda73de8cd803c2152d3b0daa841bb7d0fd2c3c393c"),
  ("th_TH", "th_TH/th_TH", "f5f1ca4e4c620ffb53eb8f8b38d80d76b6fc8eeeccf3ce2a9fa9ca07636b1820"),
  ("tr_TR", "tr_TR/tr_TR", "d4f4a71855f59ccaa593aafa4ca320d049985c6e6c82535ace387384ce837c9b"),
  ("uk_UA", "uk_UA/uk_UA", "42ad9aa906ce65e0f844aa631f936be5634b73acaf987cc49d3a25471838edb8"),
  ("vi_VN", "vi/vi_VN", "113c3502a2ee782618ba4767f7b0606d7b995f4c0a2f0d5a5c49e6a7573cdf43")]

/-- The same for languages that are missing there, from another collection. -/
private def others : List (String × String × String) := [
  ("cy_GB", "cy/index", "01233e64f206d85549ec839cd891ccbdf46337f91453bbd2624a6d3a4cd4ad59"),
  ("eu_ES", "eu/index", "8ea748c0b79269a5cad930e0c646d54dca89bb9a6f6da72411c00763a206a418"),
  ("ga_IE", "ga/index", "2b545e1ffe9d3052da3b2a5e6bc2332273fcb2df0205a76d04bf21aa1cc57036"),
  ("la", "la/index", "8698b677ac4bc6fa1ee9b405d5039a453ae4583f2e52c7bd0f6273279f6baa60"),
  ("mk_MK", "mk/index", "08d995f0040d8399f9c4f617089dbf720bc86947d46ea182a85a1bef702eb18c")]

/-- A dictionary that can be downloaded. -/
private structure Source where
  name : String
  /-- Where its two files are, without their extensions. -/
  url : String
  hash : String

private def sources : List Source :=
  let from' (root : String) (files : List (String × String × String)) : List Source :=
    files.map fun (name, path, hash) => { name, url := s!"{root}/{path}", hash }
  from' "https://raw.githubusercontent.com/LibreOffice/dictionaries/79195b017e6d70151337856c59e7d13d311d6630" libreOffice
    ++ from' "https://raw.githubusercontent.com/wooorm/dictionaries/8cfea406b505e4d7df52d5a19bce525df98c54ab/dictionaries" others

/-- The dictionary for a language such as `de_DE`. If its country has none, another one's will do. -/
private def source? (name : String) : Option Source :=
  let language (name : String) := name.takeWhile (· != '_')
  sources.find? (·.name == name) <|> sources.find? fun source => language source.name == language name

/-- The dictionaries on this computer. -/
structure Dictionaries where
  /-- Those that were downloaded have a part of their hash in the names of their files. A dictionary of someone's own can be here,
  too, such as `fi_FI.aff` and `fi_FI.dic`. -/
  folder : FilePath
  /-- Whether to download those that are missing. -/
  downloads : Bool

namespace Dictionaries

/-- Reads the affixes and the words of a dictionary, if it is in the folder. -/
private def stored? (dictionaries : Dictionaries) (name : String) : IO (Option (ByteArray × ByteArray)) := do
  let (affixes, words) := (dictionaries.folder / s!"{name}.aff", dictionaries.folder / s!"{name}.dic")
  unless (← affixes.pathExists) && (← words.pathExists) do return none
  return (← IO.FS.readBinFile affixes, ← IO.FS.readBinFile words)

private def download (dictionaries : Dictionaries) (source : Source) (name : String) : IO (ByteArray × ByteArray) := do
  let get (extension : String) : IO ByteArray := IO.FS.withTempFile fun _ file => do
    discard <| Installer.download s!"{source.url}.{extension}" file (isText := true)
    IO.FS.readBinFile file
  let (affixes, words) := (← get "aff", ← get "dic")
  unless Store.toHex (Store.sha256 (affixes ++ words)) == source.hash do
    throw <| .userError "what came is not the dictionary that this version of Typeproof knows"
  IO.FS.createDirAll dictionaries.folder
  Store.Disk.replace (dictionaries.folder / s!"{name}.aff") affixes
  Store.Disk.replace (dictionaries.folder / s!"{name}.dic") words
  Store.note s!"downloaded the dictionary {source.name} to {dictionaries.folder}"
  return (affixes, words)

/-- Reads the affixes and the words of the dictionary for a language, and downloads it first if it is missing. Returns `none` if
there is none. Names come from people's documents. -/
def read? (dictionaries : Dictionaries) (language : String) : IO (Option (ByteArray × ByteArray)) := do
  unless language.all fun c => c.isAlphanum || c == '_' do return none
  if let some own ← dictionaries.stored? language then return own
  let some source := source? language | return none
  let name := s!"{source.name}-{source.hash.take 8}"
  if let some known ← dictionaries.stored? name then return known
  if dictionaries.downloads then dictionaries.download source name else return none

end Dictionaries

end Packages
