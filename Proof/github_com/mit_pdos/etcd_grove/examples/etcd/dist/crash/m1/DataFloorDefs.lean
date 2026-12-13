/- Lean-first (no Rocq counterpart).

**The floor registry's definitions** (I-S; WAL lead 50, 2026-12-13): the retired floor (`floorRet`, `openOk`), the
conversions and the member's registry (`floorConv`, `floorMem`, `floorReg`) and the registry's owner while a store is
open (`floorInvB`), below the at-rest form `RestDBw` (`m1/DataURestW.lean`) and the born store's invariant
`dataStoreB` (`m1/DataBorn.lean`), which hold them. Their lemmas are in `m1/DataFloorRetire.lean` and
`m1/DataFloorReg.lean`.

Defs tier: definitions and their small lemmas (`floorAuth_*`). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalBootPin
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalPinF
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalKeepK
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MemberU
public import Perennial.GooseLang.NotCrashed

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std backend

section floorDefs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- (I-S) The invariants' namespace of the retired floors. -/
def floorRetN : Namespace := nroot.@"floorRet"

/-- (I-S) **A record index the opened data certifies** (`dataOpenB_pin`'s `hA`): `0`, at most the held backend's
stored index, or a held received image. -/
def openOk (d : DA) (j : Nat) : Prop :=
  j = 0 ∨ (∃ D, d.db = some D ∧ j ≤ uint.nat (metaIdx D)) ∨ d.snaps !! j ≠ none

/-- (I-S; WAL lead 55, codex-1 #92 7679200531) **A certified index with the positive-WAL evidence `pw`**: `openOk`,
and without `pw` (`pw := walSyncedIn (walOf w)` of the WAL beside `d`: false beside a WAL with no record) `0` or a held
image, what the next open re-certifies at any floor (`dataOpenB_pin`'s `hA0`). -/
def openOkW (d : DA) (pw : Prop) (j : Nat) : Prop :=
  openOk d j ∧ (¬ pw → j = 0 ∨ d.snaps !! j ≠ none)

/-- (I-S) **The floor `γf` retired at the crash that left `d`**, with the positive-WAL evidence `pw` (WAL lead 55): its
authority frozen at `f`, its receipt map frozen at `rc`, every index at most `f` and every receipt in `rc` `openOkW` of
`d` at `pw`. Persistent. -/
def floorRet (γf : GName) (d : DA) (pw : Prop) : IProp GF :=
  iprop(∃ (f : Nat) (γrc : GName) (rc : GMap w64 Unit),
    inv floorRetN (monoNatAuthOwn γf 1 f) ∗ inv floorRetN (ghostMapAuth γrc 1 rc) ∗
    ⌜rcAtF γf γrc ∧ (∀ j, j ≤ f → openOkW d pw j) ∧ ∀ k, rc !! k ≠ none → openOkW d pw (uint.nat k)⌝)

instance floorRet_persistent (γf : GName) (d : DA) (pw : Prop) : Persistent (floorRet (GF := GF) γf d pw) := by
  unfold floorRet; infer_instance

/-- (I-S) **A conversion between two floors**: a certificate at `γo` is, after opening the retired floors'
invariants, one at `γc`. Persistent. -/
def floorConv (γs γo γc : GName) : IProp GF :=
  iprop(□ ∀ x : w64, bkImage.srvSnapSd γs γo x ={↑floorRetN}=∗
    Perennial.EtcdGrove.Robust.SDK (bkImage.srvSnapSd γs γc) (uint.nat x))

instance floorConv_persistent (γs γo γc : GName) : Persistent (floorConv (GF := GF) γs γo γc) := by
  unfold floorConv; infer_instance

/-- (I-S) **`γf` is a floor of the member whose registry is `γr`.** Persistent. -/
def floorMem (γr γf : GName) : IProp GF :=
  iprop(ghostMapElem γr γf DFrac.discard ())

instance floorMem_persistent (γr γf : GName) : Persistent (floorMem (GF := GF) γr γf) := by
  unfold floorMem; infer_instance

/-- (I-S) **The member's floor registry at its current floor `γc`** (held by the data store owner): the registry's
authority, `γc` registered, and each registered floor's membership with its conversion to `γc`. -/
def floorReg (γr γs γc : GName) : IProp GF :=
  iprop(∃ S : GMap GName Unit, ghostMapAuth γr 1 S ∗ ⌜S !! γc = some ()⌝ ∗
    □ ∀ γo, ⌜S !! γo = some ()⌝ → floorMem γr γo ∗ floorConv γs γo γc)

/-- (I-S) The namespace of the registry's invariant, disjoint from the retired floors' (`floorRetN`). -/
def floorRegN : Namespace := nroot.@"floorReg"

theorem floorRetN_floorRegN_disj : (↑floorRetN : CoPset) ## ↑floorRegN := by
  unfold floorRetN floorRegN
  exact ndot_ne_disjoint nroot (by decide)

/-- (I-S) **The member's registry, held by the open store at its floor `γf`** (`γr` the member's registry, `γs` its
snapshot directory's receipts, `γd` the store's abstract state): the registry's set `S`, fixed for the generation (only
an open registers), with its table outside, and inside the invariant its authority, or, once the generation crashed
and the crash law took it out, a half of the store's abstract state. Persistent. -/
def floorInvB (γr γs γd γf : GName) : IProp GF :=
  iprop(∃ S : GMap GName Unit,
    inv floorRegN iprop(ghostMapAuth γr 1 S ∨ (crashed ∗ ∃ d : DA, dataAbsU γd (1 : Qp).half d)) ∗
    ⌜S !! γf = some ()⌝ ∗ □ ∀ γo, ⌜S !! γo = some ()⌝ → floorMem γr γo ∗ floorConv γs γo γf)

instance floorInvB_persistent (γr γs γd γf : GName) : Persistent (floorInvB (GF := GF) γr γs γd γf) := by
  unfold floorInvB; infer_instance

/-- (I-S, I-W; WAL lead 71, codex-1 #92 7680496759) **The keep's running witness of a positive floor**: the floor's
one-shot slot names the keep's handed-log list `cm` (payload `(gnPair γw (cm+1), γc)`: the list name bound in the same
shot as the store and its commit bound), and that list has a nonempty lower bound (`InvWal.walCommitLb νk.ν l`,
`l ≠ []`): what the keep's crash reads as a synced record (`histOk_entL_nz`). Persistent. -/
def floorNzK (γf : GName) : IProp GF :=
  iprop(∃ (γw γc cm : GName) (l : List LogEntry),
    walPinF γf (gnPair γw (cm + 1), γc) ∗ monoListLbOwn cm l ∗ ⌜l ≠ []⌝)

instance floorNzK_persistent (γf : GName) : Persistent (floorNzK (GF := GF) γf) := by
  unfold floorNzK; infer_instance

instance floorNzK_timeless (γf : GName) : Timeless (floorNzK (GF := GF) γf) := by
  unfold floorNzK; infer_instance

/-- (I-S, I-W; WAL lead 71, lead 70's #92 7680431063) **The positive-WAL witness of the floor `γf`**: the generation's
boot WAL (`walBootPin`) already has a synced record, or the keep's running witness (`floorNzK`). The floor rows hold
`□ (⌜0 < f⌝ → floorNz γf)`; the crash reads it through the member's wand `□ (floorNz γf -∗ ⌜walSyncedPos …⌝)`.
Persistent. -/
def floorNz (γf : GName) : IProp GF :=
  iprop((∃ w0 : Perennial.EtcdGrove.Robust.WalAbs, walBootPin γf w0 ∗ ⌜Skel.Model.walSyncedPos (walOf w0)⌝) ∨ floorNzK γf)

instance floorNz_persistent (γf : GName) : Persistent (floorNz (GF := GF) γf) := by
  unfold floorNz; infer_instance

instance floorNz_timeless (γf : GName) : Timeless (floorNz (GF := GF) γf) := by
  unfold floorNz; infer_instance

/-- (I-S; WAL lead 71) **The floor's authority with its positive-WAL witness**: the authority of the floor `γf` at `f`
and, once `f` is positive, `floorNz γf` (the floor rows' form: every raise to a positive floor brings `floorNz`). -/
def floorAuth (γf : GName) (f : Nat) : IProp GF :=
  iprop(monoNatAuthOwn γf 1 f ∗ □ (⌜0 < f⌝ → floorNz γf))

instance floorAuth_timeless (γf : GName) (f : Nat) : Timeless (floorAuth (GF := GF) γf f) := by
  unfold floorAuth; infer_instance

/-- (I-S; WAL lead 71) The floor at `0` needs no witness. -/
theorem floorAuth_zero (γf : GName) : monoNatAuthOwn (GF := GF) γf 1 0 ⊢ floorAuth γf 0 := by
  iintro Ha
  iunfold floorAuth
  iframe Ha
  iintro !> %h; exact absurd h (Nat.lt_irrefl 0)

/-- (I-S; WAL lead 71) **A raise of the floor** to `a ≥ f`, given the witness when `a` is positive; its lower bound
minted. -/
theorem floorAuth_raise (γf : GName) (f a : Nat) (h : f ≤ a) :
    floorAuth (GF := GF) γf f -∗ □ (⌜0 < a⌝ → floorNz γf) ==∗ floorAuth γf a ∗ monoNatLbOwn γf a := by
  iintro Ha #Hnz
  iunfold floorAuth at Ha
  icases Ha with ⟨Ha, -⟩
  imod (mono_nat_own_update (GF := GF) (γ := γf) a h) $$ Ha with ⟨Ha, #Hlb⟩
  imodintro
  iframe Hlb
  iunfold floorAuth
  iframe Ha Hnz

/-- (I-S; WAL lead 71) A lower bound of the floor is at most its authority. -/
theorem floorAuth_lb_valid (γf : GName) (f k : Nat) :
    floorAuth (GF := GF) γf f -∗ monoNatLbOwn γf k -∗ ⌜k ≤ f⌝ := by
  iintro Ha Hk
  iunfold floorAuth at Ha
  icases Ha with ⟨Ha, -⟩
  ihave %hv := monoNatLbOwn_valid γf 1 f k $$ Ha Hk
  ipureintro; exact hv.2

end floorDefs

end Skel
end etcd_dist
end EtcdGrove
end Perennial
