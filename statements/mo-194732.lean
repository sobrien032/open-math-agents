import Mathlib

/-!
# optimal strategies for 2-player zero-sum games of perfect information

Source: https://mathoverflow.net/questions/194732 (user5810, 24 January 2015)
Credit: @sobrien032

Question (MathOverflow 194732, user5810, 24 January 2015).
"Do finite-state 2-player zero-sum games of perfect information with only win-draw-loss outcomes
always have deterministic-and-memoryless optimal strategies for both players?
In other words, consider 2-player games of the following form:
There is a non-empty finite set of states such that neither -1 nor +1 is a state.
One of the states is designated the initial state, and each state has [a label that's either P1 or
P2] and [a finite list of probability distributions on the union of {-1,+1} with the set of states].
Starting with the initial state, the indicated player (P1 or P2) chooses one of the probability
distributions, an element is sampled from that distribution, if the element is -1 then the game
ends with the indicated player scoring -1 and the other player scoring +1, if the element is +1
then the game ends with the indicated player scoring +1 and the other player scoring -1, and if
the element is a state then reveal that state to that player and repeat this process from that
state. If the game continues forever then both players score 0.
Is it always the case that both players have optimal strategies that are deterministic and only
depend on the current state?"

`main` states the affirmative answer.

Conventions and definitions:
* A finite non-empty state space is represented by a type `S` with `[Fintype S]` together with
  a designated initial state `G.init : S` (which ensures non-emptiness).
* `Outcome S` models the disjoint union of `S` with `{-1, +1}`, ensuring neither `-1` nor `+1` is
  a state.
* `Game S` stores the initial state `init`, the player label `owner : S → Player`, and for each
  state a non-empty finite list `moves s : List (PMF (Outcome S))` of discrete probability
  distributions on `Outcome S`. Non-emptiness of `moves s` is required so that the indicated player
  always has at least one distribution to choose from.
* `History G s` records the complete finite play history starting from `G.init` and currently at
  state `s`, including every previously visited state and chosen move index (reflecting perfect
  information).
* `Strategy G p` represents an arbitrary (possibly randomized and history-dependent) behavioral
  strategy for player `p`, assigning a probability distribution `PMF (Fin (G.moves s).length)` over
  available moves to each history ending at a state owned by `p`.
* `PositionalStrategy G p` represents a deterministic memoryless strategy for player `p`, choosing
  a single move index `Fin (G.moves s).length` depending only on the current state `s`;
  `PositionalStrategy.toStrategy` embeds it into `Strategy G p` via `PMF.pure`.
* `playDist G σ τ n` is the distribution on `PlayState G` after `n` steps, where terminal outcomes
  `p1Win` (P1 scores `+1`, P2 scores `-1`) and `p2Win` (P1 scores `-1`, P2 scores `+1`) are
  absorbing. Note that at a state owned by `p2`, sampling `Outcome.plusOne` ends the game in
  `p2Win` and `Outcome.minusOne` ends it in `p1Win`, matching the question's rule that `-1`/`+1`
  is the indicated player's score.
* `p1WinProb` and `p2WinProb` are the probabilities that the game eventually ends in `p1Win` or
  `p2Win` (as the monotone suprema over `n`), and `expectedScore G σ τ = p1WinProb - p2WinProb` is
  Player 1's expected score (with infinite plays contributing `0`, and Player 2's expected score
  being `-expectedScore G σ τ`).
* Optimal strategies for both players in a 2-player zero-sum game are formalized by the standard
  saddle-point / minimax optimality condition over all strategies: `σStar` guarantees at least
  `expectedScore G σStar τStar` against every strategy `τ` of Player 2, and `τStar` holds Player 1
  to at most `expectedScore G σStar τStar` against every strategy `σ` of Player 1.
-/

namespace OMA.S_mo_194732

/-- The two players in the game. -/
inductive Player where
  | p1
  | p2

/-- The disjoint union of the state set `S` with `{-1, +1}`. -/
inductive Outcome (S : Type*) where
  | state (s : S)
  | minusOne
  | plusOne

/-- A finite-state 2-player zero-sum game of perfect information with win-draw-loss outcomes. -/
structure Game (S : Type*) where
  /-- The designated initial state. -/
  init : S
  /-- The player who moves at each state. -/
  owner : S → Player
  /-- The finite list of available probability distributions on `S ⊔ {-1, +1}` at each state. -/
  moves : S → List (PMF (Outcome S))
  /-- Every state has at least one available move. -/
  moves_nonempty : ∀ s, moves s ≠ []

/-- A finite play history starting from `G.init` and ending at state `s`. -/
inductive History {S : Type*} (G : Game S) : S → Type _ where
  | start : History G G.init
  | step {s : S} (h : History G s) (a : Fin (G.moves s).length) (s' : S) : History G s'

/-- The state of a play after finitely many steps: either still active at a history,
or terminated with Player 1 scoring `+1` (`p1Win`) or `-1` (`p2Win`). -/
inductive PlayState {S : Type*} (G : Game S) where
  | active (s : S) (h : History G s)
  | p1Win
  | p2Win

/-- A general (possibly randomized and history-dependent) behavioral strategy for player `p`. -/
abbrev Strategy {S : Type*} (G : Game S) (p : Player) :=
  ∀ {s : S}, G.owner s = p → History G s → PMF (Fin (G.moves s).length)

/-- A deterministic, memoryless (positional) strategy for player `p`. -/
abbrev PositionalStrategy {S : Type*} (G : Game S) (p : Player) :=
  ∀ {s : S}, G.owner s = p → Fin (G.moves s).length

/-- Embed a deterministic memoryless strategy into the space of all strategies. -/
noncomputable def PositionalStrategy.toStrategy {S : Type*} {G : Game S} {p : Player}
    (f : PositionalStrategy G p) : Strategy G p :=
  fun h _ => PMF.pure (f h)

/-- One step of the game from a `PlayState` under strategies `σ` and `τ`. -/
noncomputable def stepDist {S : Type*} (G : Game S)
    (σ : Strategy G .p1) (τ : Strategy G .p2) : PlayState G → PMF (PlayState G)
  | .p1Win => PMF.pure .p1Win
  | .p2Win => PMF.pure .p2Win
  | .active s h =>
    match hown : G.owner s with
    | .p1 =>
      (σ hown h).bind fun a =>
        ((G.moves s)[a]).bind fun
          | .state s' => PMF.pure (.active s' (.step h a s'))
          | .plusOne => PMF.pure .p1Win
          | .minusOne => PMF.pure .p2Win
    | .p2 =>
      (τ hown h).bind fun a =>
        ((G.moves s)[a]).bind fun
          | .state s' => PMF.pure (.active s' (.step h a s'))
          | .plusOne => PMF.pure .p2Win
          | .minusOne => PMF.pure .p1Win

/-- The distribution over `PlayState G` after `n` steps of play starting from `G.init`. -/
noncomputable def playDist {S : Type*} (G : Game S)
    (σ : Strategy G .p1) (τ : Strategy G .p2) : ℕ → PMF (PlayState G)
  | 0 => PMF.pure (.active G.init .start)
  | n + 1 => (playDist G σ τ n).bind (stepDist G σ τ)

/-- The probability that Player 1 eventually wins (scores `+1`). -/
noncomputable def p1WinProb {S : Type*} (G : Game S)
    (σ : Strategy G .p1) (τ : Strategy G .p2) : ℝ :=
  (⨆ n : ℕ, playDist G σ τ n .p1Win).toReal

/-- The probability that Player 2 eventually wins (Player 1 scores `-1`). -/
noncomputable def p2WinProb {S : Type*} (G : Game S)
    (σ : Strategy G .p1) (τ : Strategy G .p2) : ℝ :=
  (⨆ n : ℕ, playDist G σ τ n .p2Win).toReal

/-- The expected score of Player 1 (`+1` for a P1 win, `-1` for a P2 win, `0` for infinite play). -/
noncomputable def expectedScore {S : Type*} (G : Game S)
    (σ : Strategy G .p1) (τ : Strategy G .p2) : ℝ :=
  p1WinProb G σ τ - p2WinProb G σ τ

/-- Every finite-state 2-player zero-sum game of perfect information with win-draw-loss outcomes
has deterministic memoryless optimal strategies for both players. -/
theorem main :
    ∀ (S : Type*) [Fintype S] (G : Game S),
      ∃ (σStar : PositionalStrategy G .p1) (τStar : PositionalStrategy G .p2),
        (∀ σ : Strategy G .p1,
          expectedScore G σ τStar.toStrategy ≤
            expectedScore G σStar.toStrategy τStar.toStrategy) ∧
        (∀ τ : Strategy G .p2,
          expectedScore G σStar.toStrategy τStar.toStrategy ≤
            expectedScore G σStar.toStrategy τ) := by
  sorry

end OMA.S_mo_194732
