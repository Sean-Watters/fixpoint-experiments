module Type.Examples where

open import Type.Base
open import Type.Substitution

open import Data.Nat

open import Data.Thinning.Base as Th
open Th.Fin



-- For example:
`List` : ∀ {n} → Ty n → Ty n
`List` A = `μ` ("nil" ≔ `1`) `+` ("cons" ≔ (("head" ≔ weaken A) `×` ("tail" ≔ (`var` Fin.zero))))

-- We might have expected List to have type Ty 0 → Ty 0; this matches the way Agda let's us use it.
-- But being more general with our contexts allows us to be even more compositional.
-- Consider the type of non-wellfounded rose trees, νX. A × (μY. 1 + (X × Y)).
-- That is, trees with possibly infinite depth, and unbounded width.
-- The inner μ term looks very list-like; and of course it is --- these are rose trees, so every node has a /list/ of successors.
-- Normally in Agda, we would have to write this with mutual coinduction-induction,
-- and in the process would end up writing something that looks a lot like the type of lists.
-- But here, we can actually use List directly!

`CoRose` : ∀ {n} → Ty n → Ty n
`CoRose` A = `ν` ("elem" ≔ weaken A) `×` ("children" ≔ `List` (`var` Fin.zero))


-- open import Data.List

-- record CoRose (X : Set) : Set where
--   coinductive
--   field
--     head' : X
--     children : List (CoRose X)


-- Todo items:
--
-- Look into locally nameless version?
--
-- List should maybe be n -> n instead with the usage site of A being weakened by 1.
-- Currently, if we had fed in 0 in CoRose instead of 1, it would have been captured by the μ in List.
--
-- Interpret these as containers
--
-- Give a term language using the named constructors and named function definitions. Pi types?
--
-- Use parity games to prove termination??? Step 1: Construct the closure???
