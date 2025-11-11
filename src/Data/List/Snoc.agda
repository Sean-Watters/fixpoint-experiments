{-# OPTIONS --safe --cubical-compatible #-}

-- Working with snoc lists.
module Data.List.Snoc where

open import Data.List
open import Relation.Binary.PropositionalEquality

{-
data Tsil (X : Set) : Set where
  [] : Tsil X
  _-,_ : Tsil X → X → Tsil X

-- Observational equality between a list and a tsil.
-- We don't do any reversing; this is just a switch between reading
-- left-to-right and right-to-left. Useful for presenting contexts as
-- a Tsil, but then using all the usual list functions on it.
data _≈_ {X : Set} : List X → Tsil X → Set where
  [] : [] ≈ []
  _-,_ : ∀ {x y xs sy} → x ≡ y → xs ≈ sy → (x ∷ xs) ≈ (sy -, y)

toList : ∀ {X} → Tsil X → List X
toList [] = []
toList (sx -, x) = x ∷ toList sx

fromList : ∀ {X} → List X → Tsil X
fromList [] = []
fromList (x ∷ xs) = fromList xs -, x

-}

pattern _-,_ xs x = _∷_ x xs


------------------------------------------------------------------------

-- Tsil versions of standard list functions
