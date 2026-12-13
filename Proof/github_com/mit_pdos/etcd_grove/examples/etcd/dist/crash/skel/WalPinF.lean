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

/-- **The slot, shot, raw** (I-W, persistent; WAL lead 73, ledger "The slot pins the keep's list name"): the cell set
at the payload `κ`. A live shot's first component is `gnPair γw (cm+1)` (the store and the keep's list name, `walPinK`);
the pre-Start freeze's is `gnPair 0 0` (`walPinPend_set0`). Set once, by the holder of `walPinPend γf`; never changed. -/
def walPinT (γf : GName) (κ : GName × GName) : IProp GF :=
  iprop(∃ γp : GName, ⌜pinAtF γf γp⌝ ∗ dghostVar γp DFrac.discard (some κ : Option (GName × GName)))

/-- **The slot, shot** (I-W, persistent): the generation `γf`'s WAL keep is the store `κ.1` with commit bound `κ.2`
(the raw shot's projection: its first component's tag forgotten). -/
def walPinF (γf : GName) (κ : GName × GName) : IProp GF :=
  iprop(∃ t : GName, walPinT γf (gnPair κ.1 t, κ.2))

/-- **The slot, shot live** (I-W, persistent; WAL lead 73): the generation `γf`'s WAL keep is the store `γw`, with the
committed-log list name `cm` (the keep's `νk.ν.cm`) and commit bound `γc`. -/
def walPinK (γf γw cm γc : GName) : IProp GF := walPinT γf (gnPair γw (cm + 1), γc)

/-- **The generation's handed non-empty log, through the slot** (I-W, persistent; WAL lead 73, codex-1 #92 7680496759;
lead 71's `floorNzK`): the live shot's list name has a non-empty lower bound (the keep's `walHandedNz νk.ν`, stated
with `γf` alone). -/
def walPinNz (γf : GName) : IProp GF :=
  iprop(∃ (γw γc cm : GName) (l : List LogEntry), walPinK γf γw cm γc ∗ monoListLbOwn cm l ∗ ⌜l ≠ []⌝)

/-- **The slot, pending** (I-W, exclusive): the right to set the slot, given by the producer of `γf` to the WAL's
open or handover, the generation's one keep. -/
def walPinPend (γf : GName) : IProp GF :=
  iprop(∃ γp : GName, ⌜pinAtF γf γp⌝ ∗ dghostVar γp (DFrac.own 1) (none : Option (GName × GName)))

instance walPinT_persistent (γf : GName) (κ : GName × GName) : Persistent (walPinT (GF := GF) γf κ) := by
  unfold walPinT; infer_instance

instance walPinT_timeless (γf : GName) (κ : GName × GName) : Timeless (walPinT (GF := GF) γf κ) := by
  unfold walPinT; infer_instance

instance walPinF_persistent (γf : GName) (κ : GName × GName) : Persistent (walPinF (GF := GF) γf κ) := by
  unfold walPinF; infer_instance

instance walPinF_timeless (γf : GName) (κ : GName × GName) : Timeless (walPinF (GF := GF) γf κ) := by
  unfold walPinF; infer_instance

instance walPinK_persistent (γf γw cm γc : GName) : Persistent (walPinK (GF := GF) γf γw cm γc) := by
  unfold walPinK; infer_instance

instance walPinK_timeless (γf γw cm γc : GName) : Timeless (walPinK (GF := GF) γf γw cm γc) := by
  unfold walPinK; infer_instance

instance walPinNz_persistent (γf : GName) : Persistent (walPinNz (GF := GF) γf) := by
  unfold walPinNz; infer_instance

instance walPinNz_timeless (γf : GName) : Timeless (walPinNz (GF := GF) γf) := by
  unfold walPinNz; infer_instance

instance walPinPend_timeless (γf : GName) : Timeless (walPinPend (GF := GF) γf) := by
  unfold walPinPend; infer_instance

/-- **Two raw shots at one `γf` agree.** -/
theorem walPinT_agree (γf : GName) (κ1 κ2 : GName × GName) :
    ⊢ walPinT (GF := GF) γf κ1 -∗ walPinT γf κ2 -∗ ⌜κ1 = κ2⌝ := by
  iintro H1 H2
  iunfold walPinT at H1 H2
  icases H1 with ⟨%γp1, %h1, H1⟩
  icases H2 with ⟨%γp2, %h2, H2⟩
  obtain rfl := pinAtF_uniq h1 h2
  ihave %h := dghostVar_agree γp1 _ _ _ _ $$ H1 H2
  ipureintro
  exact Option.some.inj h

/-- **Two shots at one `γf` agree** (the keep's crash refutes a foreign keep's bound). -/
theorem walPinF_agree (γf : GName) (κ1 κ2 : GName × GName) :
    ⊢ walPinF (GF := GF) γf κ1 -∗ walPinF γf κ2 -∗ ⌜κ1 = κ2⌝ := by
  iintro H1 H2
  iunfold walPinF at H1 H2
  icases H1 with ⟨%t1, H1⟩
  icases H2 with ⟨%t2, H2⟩
  ihave %h := walPinT_agree γf _ _ $$ H1 H2
  ipureintro
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨ha, -⟩ := gnPair_inj h1
  exact Prod.ext ha h2

/-- **Two live shots at one `γf` agree**, the list name included (`gnPair_inj`). -/
theorem walPinK_agree (γf γw1 cm1 γc1 γw2 cm2 γc2 : GName) :
    ⊢ walPinK (GF := GF) γf γw1 cm1 γc1 -∗ walPinK γf γw2 cm2 γc2 -∗ ⌜γw1 = γw2 ∧ cm1 = cm2 ∧ γc1 = γc2⌝ := by
  iintro H1 H2
  iunfold walPinK at H1 H2
  ihave %h := walPinT_agree γf _ _ $$ H1 H2
  ipureintro
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨ha, hb⟩ := gnPair_inj h1
  exact ⟨ha, Nat.add_right_cancel hb, h2⟩

/-- The live shot's projection. -/
theorem walPinK_F (γf γw cm γc : GName) : ⊢ walPinK (GF := GF) γf γw cm γc -∗ walPinF γf (γw, γc) := by
  iintro H
  iunfold walPinK at H
  iunfold walPinF
  iexists cm + 1
  iexact H

/-- **The keep's handed log through the slot**: at the live shot `(γw, cm, γc)`, `walPinNz γf` is a non-empty lower
bound of the list `cm`. -/
theorem walPinNz_at (γf γw cm γc : GName) :
    ⊢ walPinK (GF := GF) γf γw cm γc -∗ walPinNz γf -∗ ∃ l : List LogEntry, monoListLbOwn cm l ∗ ⌜l ≠ []⌝ := by
  iintro #Hk H
  iunfold walPinNz at H
  icases H with ⟨%γw', %γc', %cm', %l, #Hk', #Hl, %hl⟩
  ihave %h := walPinK_agree γf γw cm γc γw' cm' γc' $$ Hk Hk'
  obtain ⟨-, rfl, -⟩ := h
  iexists l
  iframe Hl
  ipureintro; exact hl

/-- **A pending slot has not been shot.** -/
theorem walPinPend_walPinT (γf : GName) (κ : GName × GName) :
    ⊢ walPinPend (GF := GF) γf -∗ walPinT γf κ -∗ False := by
  iintro H1 H2
  iunfold walPinPend at H1
  iunfold walPinT at H2
  icases H1 with ⟨%γp1, %h1, H1⟩
  icases H2 with ⟨%γp2, %h2, H2⟩
  obtain rfl := pinAtF_uniq h1 h2
  ihave %h := dghostVar_agree γp1 _ _ _ _ $$ H1 H2
  exact absurd h (by simp)

/-- **A pending slot has not been shot.** -/
theorem walPinPend_walPinF (γf : GName) (κ : GName × GName) :
    ⊢ walPinPend (GF := GF) γf -∗ walPinF γf κ -∗ False := by
  iintro H1 H2
  iunfold walPinF at H2
  icases H2 with ⟨%t, H2⟩
  iapply walPinPend_walPinT γf _ $$ H1 H2

/-- **Setting the slot, raw.** -/
theorem walPinPend_setT (γf : GName) (κ : GName × GName) :
    ⊢ walPinPend (GF := GF) γf ==∗ walPinT γf κ := by
  iintro H
  iunfold walPinPend at H
  icases H with ⟨%γp, %h, H⟩
  imod dghostVar_update (some κ : Option (GName × GName)) γp _ $$ H with H
  imod dghostVar_persist γp 1 _ $$ H with H
  imodintro
  iunfold walPinT
  iexists γp
  iframe H
  ipureintro; exact h

/-- **Setting the slot live** (the WAL's `walOpen`/`walHandover`, once): the pending cell becomes the live shot at the
keep's store, list name and commit bound; its projection is `walPinF γf (γw, γc)`. -/
theorem walPinPend_setK (γf γw cm γc : GName) :
    ⊢ walPinPend (GF := GF) γf ==∗ walPinK γf γw cm γc ∗ walPinF γf (γw, γc) := by
  iintro H
  imod walPinPend_setT γf (gnPair γw (cm + 1), γc) $$ H with #H
  imodintro
  isplitr
  · iunfold walPinK; iexact H
  iunfold walPinF; iexists cm + 1; iexact H

/-- **Setting the slot at the pre-Start freeze** (tag `0`: no live shot, `walPinK`, agrees with it). -/
theorem walPinPend_set0 (γf γw γc : GName) :
    ⊢ walPinPend (GF := GF) γf ==∗ walPinF γf (γw, γc) ∗ □ (walPinNz γf -∗ False) := by
  iintro H
  imod walPinPend_setT γf (gnPair γw 0, γc) $$ H with #H
  imodintro
  isplitr
  · iunfold walPinF; iexists 0; iexact H
  iintro !> Hn
  iunfold walPinNz at Hn
  icases Hn with ⟨%γw', %γc', %cm', %l, Hk, -, -⟩
  iunfold walPinK at Hk
  ihave %h := walPinT_agree γf _ _ $$ H Hk
  obtain ⟨h1, -⟩ := Prod.mk.inj h
  have := (gnPair_inj h1).2
  omega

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

/-- **The keep's conversion** (I-W; WAL lead 73): at the live shot naming the keep's list `ν.cm`, the generation's
`walPinNz γf` is the keep's `walHandedNz ν`. -/
theorem walPinNz_handed (γf γw γc : GName) (ν : WalNames GF) :
    ⊢ walPinK (GF := GF) γf γw ν.cm γc -∗ □ (walPinNz γf -∗ walHandedNz ν) := by
  iintro #Hk
  iintro !> Hn
  ihave H := walPinNz_at γf γw ν.cm γc $$ Hk Hn
  icases H with ⟨%l, #Hl, %hl⟩
  iunfold walHandedNz
  iexists l
  isplitr
  · iunfold walCommitLb; iexact Hl
  ipureintro; exact hl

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
