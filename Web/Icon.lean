import Web.Html

/-! Line drawings for buttons, on a grid of 16 by 16. -/

namespace Web

namespace Icon

variable {μ : Type}

open Html Attribute

def draw (path : String) : Html μ := icon #[path]

/-- The mark of Typeproof: the square that ends a proof, with a T cut out of it. -/
def mark : Html μ :=
  node "svg" #[.attribute "viewBox" "0 0 16 16", aria "hidden" "true"]
    #[node "path" #[.attribute "d" "M1 0h14a1 1 0 0 1 1 1v14a1 1 0 0 1-1 1H1a1 1 0 0 1-1-1V1a1 1 0 0 1 1-1z\
      M3 3v3.8h.9C4.1 5.1 4.7 4.5 6 4.5h1v6.7c0 .6-.4.8-1.6.8H5v1h6v-1h-.4c-1.2 0-1.6-.2-1.6-.8V4.5h1c1.3 0 1.9.6 2.1 2.3h.9\
      V3z"] #[]]

def file : Html μ := draw "M9 1.75H3.75v12.5h8.5V5zM9 1.75V5h3.25"
def folder : Html μ := draw "M1.75 12.75v-9.5h4.5l1.5 2h6.5v7.5z"
def image : Html μ := draw "M2 3h12v10H2zM2 11l3.5-3.5 2.5 2.5 2-2 4 4M10.5 6h.01"
def turn : Html μ := draw "M6 4l4 4-4 4"
def unfold : Html μ := draw "M4 6l4 4 4-4"
def add : Html μ := draw "M8 3v10M3 8h10"
def newFile : Html μ := draw "M8 14.25H3.75V1.75H9L12.25 5v3M9 1.75V5h3.25M12 10.25v4M10 12.25h4"
def newFolder : Html μ := draw "M8 12.75H1.75v-9.5h4.5l1.5 2h6.5V8M12 10.25v4M10 12.25h4"
def upload : Html μ := draw "M8 10.25V2.5M4.75 5.5 8 2.25l3.25 3.25M2.5 10.5v3h11v-3"
def download : Html μ := draw "M8 2.25V10M4.75 7 8 10.25 11.25 7M2.5 10.5v3h11v-3"
def more : Html μ := draw "M3.4 8a.6.6 0 1 0 1.2 0 .6.6 0 1 0-1.2 0M7.4 8a.6.6 0 1 0 1.2 0 .6.6 0 1 0-1.2 0M11.4 8a.6.6 0 1 0 1.2 0 .6.6 0 1 0-1.2 0"
def history : Html μ := draw "M2.75 8A5.25 5.25 0 1 0 4.4 4.2L2.5 6M2.5 2.75V6h3.25M8 5v3.25l2.25 1.25"
def search : Html μ := draw "M7 11.75a4.75 4.75 0 1 0 0-9.5 4.75 4.75 0 0 0 0 9.5ZM10.5 10.5 14 14"
def sun : Html μ :=
  draw "M8 10.75a2.75 2.75 0 1 0 0-5.5 2.75 2.75 0 0 0 0 5.5ZM8 1.5v1.25M8 13.25v1.25M1.5 8h1.25M13.25 8h1.25M3.4 3.4l.9.9M11.7 11.7l.9.9M3.4 12.6l.9-.9M11.7 4.3l.9-.9"
def moon : Html μ := draw "M13.25 9.6A5.6 5.6 0 0 1 6.4 2.75a5.6 5.6 0 1 0 6.85 6.85Z"
def halfMoon : Html μ := draw "M8 14A6 6 0 1 0 8 2a6 6 0 0 0 0 12ZM8 2v12M10 2.4v11.2M12 3.6v8.8"
def close : Html μ := draw "M4 4l8 8M12 4l-8 8"
def up : Html μ := draw "M8 12.5v-9M4.5 7 8 3.5 11.5 7"
def down : Html μ := draw "M8 3.5v9M4.5 9 8 12.5 11.5 9"
def left : Html μ := draw "M12.5 8h-9M7 4.5 3.5 8 7 11.5"
def right : Html μ := draw "M3.5 8h9M9 4.5 12.5 8 9 11.5"
def undo : Html μ := draw "M5.5 3 2.75 5.75 5.5 8.5M2.75 5.75h6.5a3.75 3.75 0 0 1 0 7.5H6"
def redo : Html μ := draw "M10.5 3l2.75 2.75L10.5 8.5M13.25 5.75h-6.5a3.75 3.75 0 0 0 0 7.5H10"
def keyboardAway : Html μ := draw "M1.75 2.75h12.5v7H1.75zM4 5h.01M6.7 5h.01M9.3 5h.01M12 5h.01M5 7.5h6M6 12.25l2 2 2-2"
def people : Html μ :=
  draw "M6 8a2.4 2.4 0 1 0 0-4.8A2.4 2.4 0 0 0 6 8ZM1.75 13.25C2 11.1 3.7 10 6 10s4 1.1 4.25 3.25M10.75 3.4a2.4 2.4 0 0 1 0 4.4M12 10.3c1.3.5 2.1 1.5 2.25 2.95"
def person : Html μ := draw "M8 7.75a2.75 2.75 0 1 0 0-5.5 2.75 2.75 0 0 0 0 5.5ZM2.75 13.75C3.1 11.4 5.2 10 8 10s4.9 1.4 5.25 3.75"
def link : Html μ := draw "M6.75 9.25a2.75 2.75 0 0 0 3.9 0l2.3-2.3a2.75 2.75 0 0 0-3.9-3.9l-1 1M9.25 6.75a2.75 2.75 0 0 0-3.9 0l-2.3 2.3a2.75 2.75 0 0 0 3.9 3.9l1-1"
def signOut : Html μ := draw "M6.5 2.75h-4v10.5h4M10.25 5l3 3-3 3M13.25 8H6"
def side : Html μ := draw "M2 3h12v10H2zM6 3v10"
def stop : Html μ := draw "M4 4h8v8H4z"
def follow : Html μ := draw "M13.25 7A5.4 5.4 0 0 0 3.6 4.9L2.5 6.25M2.5 3v3.25h3.25M2.75 9a5.4 5.4 0 0 0 9.65 2.1l1.1-1.35M13.5 13V9.75h-3.25"
def less : Html μ := draw "M3 8h10"
def fitWidth : Html μ := draw "M2 3v10M14 3v10M4.5 8h7M6.5 6l-2 2 2 2M9.5 6l2 2-2 2"
def toPdf : Html μ := draw "M2.5 8h8M7 4.5 10.5 8 7 11.5M13.5 3v10"
def toSource : Html μ := draw "M13.5 8h-8M9 4.5 5.5 8 9 11.5M2.5 3v10"
def check : Html μ := draw "M3 8.5 6.5 12 13 4.5"
def trash : Html μ := draw "M2.75 4.25h10.5M6 4.25v-2h4v2M4 4.25l.6 9.5h6.8l.6-9.5"
def copy : Html μ := draw "M5.75 5.25h7.5v8.5h-7.5zM3.75 10.75h-1v-8.5h7.5v1"
def pencil : Html μ := draw "M10.5 2.75l2.75 2.75-7.75 7.75-3.25.5.5-3.25z"
def branch : Html μ :=
  draw "M4.75 5.5v5M4.75 5.5a1.75 1.75 0 1 0 0-3.5 1.75 1.75 0 0 0 0 3.5ZM4.75 14a1.75 1.75 0 1 0 0-3.5 1.75 1.75 0 0 0 0 3.5ZM11.25 7a1.75 1.75 0 1 0 0-3.5 1.75 1.75 0 0 0 0 3.5ZM11.25 7c0 2.75-6.5 1-6.5 3.5"
def comment : Html μ := draw "M2.25 3h11.5v8.25H7.75L5 13.75v-2.5H2.25z"
def newComment : Html μ := draw "M2.25 3h11.5v8.25H7.75L5 13.75v-2.5H2.25zM8 5.1v4M6 7.1h4"
def lines : Html μ := draw "M2.75 4h10.5M2.75 8h10.5M2.75 12h6.5"

end Icon

end Web
