/- Lean-first (no Rocq counterpart).

**`WLb`'s one-shot slot at the generation's name** (I-W; D25, ledger 2026-12-12 "D25: `WLb`'s one-shot slot";
proving-3 #92 7661137202). `ImgR.WLb L γf j` says the WAL's durable commit is at least `j`. Its instance has to name
the WAL keep of the generation `γf`, so that the keep's crash can check a bound against **its own** commit bound.
`γf` is the data store's name, and it alone does not determine the keep (`sdAtR γw γd γf` is not unique in `γw`).

The slot is a ghost variable `γp`, which `γf` carries the way it carries the boot pin's `γb`
(`γf = gnEnc (gnPair γb (gnPair γp c)) k`). It is allocated pending (`walPinPend γf`, exclusive, at `none`) by the
producer of `γf`, and set exactly once to the keep's names `κ = (γw, γc)` by the one holder of the pending cell, the
WAL's `walOpen`/`walHandover`. Once shot it is discarded (`walPinF γf κ`, persistent), so two shots agree
(`walPinF_agree`) and a pending cell has not been shot (`walPinPend_walPinF`).

`walLbF` is `ImgR.WLb`'s instance: the keep's commit lower bound through the slot, or the boot pin's at-rest WAL.

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalBootPin
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.WalDurCommit
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.Node
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrash

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Perennial.EtcdGrove.Robust

section slot
variable [GooseExts] {GF : BundledGFunctors} [AllG GF]

/-- **The slot's convention on `γf`** (I-W): `γf` carries `γp` in the second slot of `gnEnc` (`gnEnc c (gnEnc γp k)`),
orthogonal to `DataGB.code` (`c = gnPair γb (gnPair γrc …)`), so `walBootPin`, `rcAtF`, and `pinAtF` coexist on one
`γf` with no change to `DataGB`. -/
def pinAtF (γf γp : GName) : Prop := ∃ c k, γf = gnEnc c (gnEnc γp k)

theorem pinAtF_uniq {γf γp1 γp2 : GName} (h1 : pinAtF γf γp1) (h2 : pinAtF γf γp2) : γp1 = γp2 := by
  obtain ⟨c1, k1, rfl⟩ := h1
  obtain ⟨c2, k2, h⟩ := h2
  exact (gnEnc_inj _ _ _ _ (gnEnc_inj _ _ _ _ h).1).2

/-- **The slot, shot** (I-W, persistent): the generation `γf`'s WAL keep is the store `κ.1` with commit bound `κ.2`.
Set once, by the holder of `walPinPend γf`; never changed. -/
def walPinF (γf : GName) (κ : GName × GName) : IProp GF :=
  iprop(∃ γp : GName, ⌜pinAtF γf γp⌝ ∗ dghostVar γp DFrac.discard (some κ : Option (GName × GName)))

/-- **The slot, pending** (I-W, exclusive): the right to set the slot, given by the producer of `γf` to the WAL's
open or handover, the generation's one keep. -/
def walPinPend (γf : GName) : IProp GF :=
  iprop(∃ γp : GName, ⌜pinAtF γf γp⌝ ∗ dghostVar γp (DFrac.own 1) (none : Option (GName × GName)))

instance walPinF_persistent (γf : GName) (κ : GName × GName) : Persistent (walPinF (GF := GF) γf κ) := by
  unfold walPinF; infer_instance

instance walPinF_timeless (γf : GName) (κ : GName × GName) : Timeless (walPinF (GF := GF) γf κ) := by
  unfold walPinF; infer_instance

instance walPinPend_timeless (γf : GName) : Timeless (walPinPend (GF := GF) γf) := by
  unfold walPinPend; infer_instance

/-- **Two shots at one `γf` agree** (the keep's crash refutes a foreign keep's bound). -/
theorem walPinF_agree (γf : GName) (κ1 κ2 : GName × GName) :
    ⊢ walPinF (GF := GF) γf κ1 -∗ walPinF γf κ2 -∗ ⌜κ1 = κ2⌝ := by
  iintro H1 H2
  iunfold walPinF at H1 H2
  icases H1 with ⟨%γp1, %h1, H1⟩
  icases H2 with ⟨%γp2, %h2, H2⟩
  obtain rfl := pinAtF_uniq h1 h2
  ihave %h := dghostVar_agree γp1 _ _ _ _ $$ H1 H2
  ipureintro
  exact Option.some.inj h

/-- **A pending slot has not been shot.** -/
theorem walPinPend_walPinF (γf : GName) (κ : GName × GName) :
    ⊢ walPinPend (GF := GF) γf -∗ walPinF γf κ -∗ False := by
  iintro H1 H2
  iunfold walPinPend at H1
  iunfold walPinF at H2
  icases H1 with ⟨%γp1, %h1, H1⟩
  icases H2 with ⟨%γp2, %h2, H2⟩
  obtain rfl := pinAtF_uniq h1 h2
  ihave %h := dghostVar_agree γp1 _ _ _ _ $$ H1 H2
  exact absurd h (by simp)

/-- **Setting the slot** (the WAL's `walOpen`/`walHandover`, once): the pending cell becomes the shot `κ`. -/
theorem walPinPend_set (γf : GName) (κ : GName × GName) :
    ⊢ walPinPend (GF := GF) γf ==∗ walPinF γf κ := by
  iintro H
  iunfold walPinPend at H
  icases H with ⟨%γp, %h, H⟩
  imod dghostVar_update (some κ : Option (GName × GName)) γp _ $$ H with H
  imod dghostVar_persist γp 1 _ $$ H with H
  imodintro
  iunfold walPinF
  iexists γp
  iframe H
  ipureintro; exact h

/-- **Allocating the slot** (the producer of `γf`): a fresh pending ghost variable `γp`. -/
theorem walPinPend_alloc :
    ⊢ |==> ∃ γp : GName, dghostVar (GF := GF) γp (DFrac.own 1) (none : Option (GName × GName)) :=
  dghostVar_alloc (GF := GF) _

theorem walPinPend_of {γf γp : GName} (h : pinAtF γf γp) :
    ⊢ dghostVar (GF := GF) γp (DFrac.own 1) (none : Option (GName × GName)) -∗ walPinPend γf := by
  iintro H
  iunfold walPinPend
  iexists γp
  iframe H
  ipureintro; exact h

/-- The slot's convention is orthogonal to the code `c`: `fun γf => ∃ k, γf = gnEnc c (gnEnc γp k)` is infinite and
gives both `pinAtF γf γp` and `∃ k', γf = gnEnc c k'`. -/
theorem pinAtF_infinite_at (c γp : Nat) : PredInfinite (fun γf => ∃ k, γf = gnEnc c (gnEnc γp k)) := by
  have hmax : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons y ys ih =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih x h) (Nat.le_max_right _ _)
  intro xs
  refine ⟨gnEnc c (gnEnc γp (xs.foldr max 0 + 1)), ⟨_, rfl⟩, fun hm => ?_⟩
  have h1 := hmax xs _ hm
  have h2 := gnEnc_ge c (gnEnc γp (xs.foldr max 0 + 1))
  have h3 := gnEnc_ge γp (xs.foldr max 0 + 1)
  omega

theorem pinAtF_bootPin {γf γb c' γp k : Nat} (h : γf = gnEnc (gnPair γb c') (gnEnc γp k)) :
    pinAtF γf γp ∧ ∃ c'' k', γf = gnEnc (gnPair γb c'') k' :=
  ⟨⟨gnPair γb c', k, h⟩, ⟨c', gnEnc γp k, h⟩⟩

end slot

section lb
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable {P : Perennial.EtcdGrove.Skel.Model.Params}

attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

/-- **`ImgR.WLb`'s instance** (I-W; ledger `5a7264a25f` amended (B), with the slot made concrete): the WAL's durable
commit is at least `j`, either through the generation's keep (its commit bound `κ.2`, named by the slot) or, before
the keep exists, from the at-rest WAL the boot pin recorded. `αw` is the realization's map to the model's WAL. -/
def walLbF (αw : WalAbs → Perennial.EtcdGrove.Skel.Model.WalAbsG P.Md (Perennial.EtcdGrove.Skel.Model.RS P)) (γf : GName) (j : Nat) : IProp GF :=
  iprop((∃ κ : GName × GName, walPinF γf κ ∗ rnCommitLb κ.2 j) ∨
    (∃ w0 : WalAbs, walBootPin γf w0 ∗ ⌜Perennial.EtcdGrove.Skel.Model.walDurCommitGe (αw w0) j ∧ (0 < j → Perennial.EtcdGrove.Skel.Model.walSyncedPos (αw w0))⌝))

instance walLbF_persistent (αw : WalAbs → Perennial.EtcdGrove.Skel.Model.WalAbsG P.Md (Perennial.EtcdGrove.Skel.Model.RS P)) (γf : GName) (j : Nat) :
    Persistent (walLbF (GF := GF) αw γf j) := by
  unfold walLbF rnCommitLb; infer_instance

instance walLbF_timeless (αw : WalAbs → Perennial.EtcdGrove.Skel.Model.WalAbsG P.Md (Perennial.EtcdGrove.Skel.Model.RS P)) (γf : GName) (j : Nat) :
    Timeless (walLbF (GF := GF) αw γf j) := by
  unfold walLbF rnCommitLb; infer_instance

end lb

end Skel
end etcd_dist
end EtcdGrove
end Perennial
