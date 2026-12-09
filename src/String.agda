{-# OPTIONS --without-K --exact-split #-}
module String where

import Builtin.String as String

open String public using ( String )
  renaming
  ( primStringToList   to toList
  ; primStringEquality to _≈?_
  ; primStringFromList to fromList
  ; primShowString     to show
  )
