/-! Telling spaces between words from other gaps in a line. -/

namespace Tex

/-- The widest gap beside a letter that is no space between words yet, if the spaces of its font are `space` wide. Fonts for
symbols have no spaces and get no answer. Between two fonts the smaller limit counts, since a space can be that of either.

The limit is just below a thin space, such as that between a number and its unit: TeX hardly ever shrinks the spaces of a
line that far, and hardly any two letters are that far apart within a word. -/
def shortGap? (space : Int) : Option Int := if space ≤ 0 then none else some (space * 23 / 50)

end Tex
