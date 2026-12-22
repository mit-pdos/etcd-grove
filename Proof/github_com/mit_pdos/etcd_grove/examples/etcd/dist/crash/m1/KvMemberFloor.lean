/- The KV revision a member has shown its clients, kept across its crashes (Lean-first, #102 item 9).

`seen γ n` (persistent, `γ` the member's stable name): the member has served a KV log of `n` entries, and every
later serializable read it answers, by this process or a restarted one, is of a log at least that long
(`local_floor`). A completed quorum read at the member gives it (`observe`): the health endpoints' promise. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberFloor
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVStoreCore

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.kvfloor
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3 go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors}

def floorN : Namespace := nroot .@ "member_kv_floor"

def seen [AllG GF] (γ : GName) (n : Nat) : IProp GF := monoNatLbOwn γ n

instance seen_persistent [AllG GF] (γ : GName) (n : Nat) : Persistent (seen (GF := GF) γ n) := by
  unfold seen; infer_instance

instance seen_timeless [AllG GF] (γ : GName) (n : Nat) : Timeless (seen (GF := GF) γ n) := by
  unfold seen; infer_instance

/-- The member's authority, at the KV log of the committed raft log `H`. -/
def member [AllG GF] (γ : GName) (k : KVNames) (H : List EntryModel) : IProp GF :=
  iprop(monoNatAuthOwn γ 1 (kvModel k H).length ∗ monoListLbOwn k.rlog H)

/-- The store whose log's ghost name is `l` has reached the KV log of `H`. -/
def covers [AllG GF] (k : KVNames) (l : GName) (H : List EntryModel) : IProp GF :=
  monoListLbOwn l (kvModel k H)

instance member_timeless [AllG GF] (γ : GName) (k : KVNames) (H : List EntryModel) :
    Timeless (member (GF := GF) γ k H) := by unfold member; infer_instance
instance covers_timeless [AllG GF] (k : KVNames) (l : GName) (H : List EntryModel) :
    Timeless (covers (GF := GF) k l H) := by unfold covers; infer_instance
instance covers_persistent [AllG GF] (k : KVNames) (l : GName) (H : List EntryModel) :
    Persistent (covers (GF := GF) k l H) := by unfold covers; infer_instance

theorem covers_prefix [AllG GF] (k : KVNames) (l : GName) {A H : List EntryModel} (h : A <+: H) :
    covers (GF := GF) k l H ⊢ covers k l A := by
  unfold covers; exact monoListLbOwn_le _ (kvModel_prefix k A H h)

theorem member_alloc [AllG GF] (k : KVNames) :
    ⊢ |==> ∃ γ, member (GF := GF) γ k [] := by
  unfold member
  imod mono_nat_own_alloc (GF := GF) (kvModel k []).length with ⟨%γ, H, -⟩
  imod monoListLbOwn_nil (GF := GF) (A := EntryModel) k.rlog with #HL
  imodintro; iexists γ; iframe H HL

variable [hG : HeapGS HasLC.hasLC GF]

abbrev floorStart (γ : GName) (k : KVNames) (H : List EntryModel) : IProp GF :=
  floor.start floorN (member γ k) (covers k) H
abbrev floorCrash (γ : GName) (k : KVNames) : IProp GF := floor.crash floorN (member γ k) (covers k)
/-- The generation whose store is `l` has claimed the floor, found at `H` (`floor.claimed`). -/
abbrev floorClaimed (γ : GName) (k : KVNames) (H : List EntryModel) (l : GName) : IProp GF :=
  floor.claimed floorN (member γ k) (covers k) H l
abbrev floorLive (γ : GName) (k : KVNames) (l : GName) : IProp GF :=
  floor.live floorN (member γ k) (covers k) l

theorem memberFloor_alloc (γ : GName) (k : KVNames) (H : List EntryModel) :
    member (GF := GF) γ k H ⊢ |={⊤}=> monoListLbOwn k.rlog H ∗ floorStart γ k H ∗ floorCrash γ k := by
  iintro H
  iunfold member at H
  icases H with ⟨Ha, #HL⟩
  iframe HL
  iapply floor.alloc
  iunfold member; iframe Ha HL

/-- **A log the claiming store has reached is a floor**, whether or not the member serves its clients yet: `L`
committed, its KV log reached by the store `l`. -/
theorem observe (γ : GName) (k : KVNames) (H₀ : List EntryModel) (l : GName) (L : List EntryModel) (E : CoPset)
    (hE : ↑floorN ⊆ E) :
    floorClaimed (GF := GF) γ k H₀ l ∗ notCrashed ∗ monoListLbOwn k.rlog L ∗ monoListLbOwn l (kvModel k L) ⊢
      |={E}=> notCrashed ∗ seen γ (kvModel k L).length := by
  iintro ⟨#Hc, Hnc, #HL, #Hl⟩
  iapply floor.raise floorN (member γ k) (covers k) H₀ l E hE
  iframe Hc Hnc
  iintro %H Hf
  iunfold member at Hf
  icases Hf with ⟨Ha, #HH⟩
  ihave %hc := mono_list_lb_valid k.rlog H L $$ HH HL
  rcases hc with h | h
  · imod mono_nat_own_update (kvModel k L).length (kvModel_prefix k H L h).length_le $$ Ha with ⟨Ha, #Hs⟩
    imodintro; iexists L
    iunfold member; iunfold seen; iframe Ha HL Hs
    iright; iunfold covers; iexact Hl
  · ihave #Hs := monoNatLbOwn_get γ 1 _ $$ Ha
    imodintro; iexists H
    iunfold member; iunfold seen; iframe Ha HH
    isplitr
    · ileft; ipureintro; rfl
    iapply monoNatLbOwn_le _ (kvModel_prefix k L H h).length_le $$ Hs

/-- **Every read of the serving store is at a log as long as the floor.** -/
theorem local_floor (γ : GName) (k : KVNames) (l : GName) (n : Nat) (E : CoPset) (hE : ↑floorN ⊆ E) :
    floorLive (GF := GF) γ k l ∗ notCrashed ∗ seen γ n ⊢ |={E}=> notCrashed ∗
      ∃ F : mvcc.Log, ⌜n ≤ F.length⌝ ∗ monoListLbOwn l F := by
  iintro ⟨#Hlive, Hnc, #Hs⟩
  iapply floor.access floorN (member γ k) (covers k) l E hE
  iframe Hlive Hnc
  iintro %H ⟨Hf, #HC⟩
  iunfold member at Hf
  icases Hf with ⟨Ha, #HH⟩
  iunfold seen at Hs
  ihave %hn := monoNatLbOwn_valid γ 1 _ n $$ Ha Hs
  imodintro; iexists H
  iunfold member; iframe Ha HH HC
  iexists kvModel k H
  iunfold covers at HC; iframe HC
  ipureintro; first | exact hn | exact hn.2

end Perennial.EtcdGrove.etcd_dist.kvfloor
