{-# OPTIONS --without-K --exact-split #-}
module Builtin.String where

open import MLTT.Spartan
open import MLTT.Athenian
open import Builtin.Char

postulate String : Set
{-# BUILTIN STRING String #-}

primitive
  primStringToList   : String → List Char
  primStringFromList : List Char → String
  primStringAppend   : String → String → String
  primStringEquality : String → String → Bool
  primShowChar       : Char → String
  primShowString     : String → String
  primShowNat        : ℕ → String
