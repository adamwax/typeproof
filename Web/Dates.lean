import Std.Data.HashMap
import Web.Clock
import Web.Effect

/-! When things on a page happened, in words. Only the browser knows what day it was there. -/

namespace Web

open Collab

structure Dates where
  /-- What the clock was asked for. -/
  times : List Time := []
  /-- Such a time in words. -/
  words : Std.HashMap Time String := ∅
deriving Repr, Inhabited

namespace Dates

/-- Asks the clock about these times, unless it was asked already. -/
def ask (times : List Time) : Act Dates Unit := do
  if times != (← get).times then
    modify ({ · with times })
    cause (.readClock times.toArray)

/-- Has `ask` ask the clock once more, because a day may have passed. -/
def askAgain : Act Dates Unit := modify ({ · with times := [] })

/-- Takes in what the clock says. -/
def answer (moments : Array (Time × Moment)) (inWords : Moment → String) : Act Dates Unit :=
  modify ({ · with words := .ofList (moments.toList.map fun (time, moment) => (time, inWords moment)) })

end Dates

end Web
