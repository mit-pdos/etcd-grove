/- A pair receives one call from each of two sessions. Its first caller
leaves the comparison and the acquisition evidence for the second caller.
The second takes both before unlocking, so they survive the RPC. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvFence
public import Perennial.Proof.sync.Mutex__Lock
public import Perennial.Proof.sync.Mutex__Unlock
public import Perennial.Ghost.GhostVar

@[expose] public section

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net concurrency
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [go.Semantics] [EM : EtcdModel GF]

def fenceTurn (names : Bool → GName) (side : Bool) : IProp GF :=
  ghostVar (names side) 1 (0 : Nat)

def savedFence (pfx : GoString) (id : w64) (ptr : Loc) : IProp GF :=
  iprop(∃ (cmp : go_etcd_io.etcd.client.v3.Cmp) (key : GoString) (rev R : w64)
      (resp : Loc) (fresh : Bool),
    ptr ↦ cmp ∗ cmpAt cmp (createGuard key rev) ∗
    fenceAt pfx rev R ∗ acquisition pfx key id rev resp fresh)

/-- A nonempty slot either holds the first caller's evidence or has
already given it to the second caller. In the latter case both turns
have been spent, and the pointer in the Go struct is never read again. -/
def fenceSlot (names : Bool → GName) (ids : Bool → w64) (pfx : GoString) (ptr : Loc) : IProp GF :=
  iprop((∃ side : Bool, fenceTurn names side ∗ savedFence pfx (ids side) ptr) ∨
    (fenceTurn names false ∗ fenceTurn names true))

def fencePairInv (names : Bool → GName) (ids : Bool → w64) (pfx : GoString) (pair : Loc) : IProp GF :=
  iprop(∃ ptr : Loc, structFieldRef client.fencePair go!"first" pair ↦ ptr ∗
    (⌜ptr = null⌝ ∨ (⌜ptr ≠ null⌝ ∗ fenceSlot names ids pfx ptr)))

theorem fenceSlot_take (names : Bool → GName) (ids : Bool → w64) (pfx : GoString) (ptr : Loc)
    (side : Bool) (hne : ids false ≠ ids true) :
    fenceSlot names ids pfx ptr ∗ fenceTurn names side ⊢
    fenceSlot (GF := GF) names ids pfx ptr ∗
      ∃ id : w64, ⌜id ≠ ids side⌝ ∗ savedFence pfx id ptr := by
  iintro ⟨Hslot, Hme⟩
  iunfold fenceSlot at Hslot
  icases Hslot with (⟨%other, Ho, Hsaved⟩ | ⟨Hl, Hr⟩)
  · by_cases he : other = side
    · subst other
      iunfold fenceTurn at Ho Hme
      ihave %Hv := ghostVar_valid_2 _ _ _ _ _ $$ Ho Hme
      exact absurd Hv.1 (Qp_one_add_not_le _)
    isplitl [Ho Hme]
    · iunfold fenceSlot; iright
      cases other <;> cases side <;> first | contradiction | iframe
    iexists (ids other)
    iframe Hsaved
    ipureintro
    cases other <;> cases side <;> first | contradiction | exact hne | exact Ne.symm hne
  · iunfold fenceTurn at Hl Hr Hme
    cases side
    · ihave %Hv := ghostVar_valid_2 _ _ _ _ _ $$ Hl Hme
      exact absurd Hv.1 (Qp_one_add_not_le _)
    · ihave %Hv := ghostVar_valid_2 _ _ _ _ _ $$ Hr Hme
      exact absurd Hv.1 (Qp_one_add_not_le _)

variable [client.Assumptions]

def isFencePair (names : Bool → GName) (ids : Bool → w64) (pfx : GoString) (pair : Loc) : IProp GF :=
  iprop(∃ γ, sync.isMutex γ (structFieldRef client.fencePair go!"mu" pair)
    (fencePairInv names ids pfx pair))

instance isFencePair_persistent (names : Bool → GName) (ids : Bool → w64) (pfx : GoString) (pair : Loc) :
    Persistent (isFencePair (GF := GF) names ids pfx pair) := by
  unfold isFencePair; infer_instance

theorem isFencePair_alloc (ids : Bool → w64) (pfx : GoString) (pair : Loc) (E : CoPset) :
    pair ↦ zero_val client.fencePair ⊢ |={E}=> ∃ names : Bool → GName,
      isFencePair (GF := GF) names ids pfx pair ∗ fenceTurn names false ∗ fenceTurn names true := by
  iintro H
  iStructNamed H
  imod ghostVar_alloc (GF := GF) (0 : Nat) with ⟨%l, Hl⟩
  imod ghostVar_alloc (GF := GF) (0 : Nat) with ⟨%r, Hr⟩
  let names := fun b : Bool => if b then r else l
  iexists names
  isplitl [mu first]
  · iunfold isFencePair
    iapply sync.init_Mutex (fencePairInv names ids pfx pair) E _ $$ mu
    inext
    iunfold fencePairInv
    iexists null
    isplitl [first]
    · iExactEq first; rfl
    ileft; ipureintro; rfl
  imodintro
  isplitl [Hl]
  · iExactEq Hl; rfl
  iExactEq Hr; rfl

end Perennial.EtcdGrove.etcd_dist_client
