/- The client address pins one lease history for the life of the member.
The current lessor remains free to choose its own locations on recovery. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseStableHistory

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.leaseview

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors}

def viewN : Namespace := nroot .@ "member_lease_view"

section global
variable [G : GooseGlobalGS HasLC.hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

def histInv (γ δ : GName) (k : KVNames) : IProp GF :=
  inv viewN iprop(∃ L, ⌜validLog k L⌝ ∗ monoListLbOwn k.rlog L ∗ monoNatLbOwn δ L.length ∗ monoListAuthOwn γ 1 (history k L))

/-- The single authority for the highest log position made observable at
this member. Knowing a committed log prefix alone never entitles a caller
to publish it at another member. -/
def member (γl : GName) (k : KVNames) (H : List EntryModel) : IProp GF :=
  iprop(∃ γr : lease.LessorRdNames, lease.lessorPinR γl γr ∗ monoListLbOwn k.rlog H ∗
    monoNatAuthOwn γr.2.1 1 H.length)

def seen (γl : GName) (i : Nat) : IProp GF :=
  iprop(∃ γr : lease.LessorRdNames, lease.lessorPinR γl γr ∗ monoNatLbOwn γr.2.1 i)

instance seen_persistent (γl : GName) (i : Nat) : Persistent (seen (GF := GF) γl i) := by
  unfold seen; infer_instance

def reqInv (γ : GName) (k : KVNames) : IProp GF :=
  inv viewN iprop(∃ R : GMap w64 w64, ghostMapAuth γ 1 R ∗
    □ ∀ (id t : w64), ⌜R.lookup id = some t⌝ -∗ id ↪[γ]□ t ∗
      ∃ L, monoListLbOwn k.rlog L ∗ ⌜validLog k L ∧ (id,t) ∈ kvLeases k L⌝)

def stable (γl : GName) (k : KVNames) : IProp GF :=
  iprop(∃ γr : lease.LessorRdNames, lease.lessorPinR γl γr ∗ ⌜γr.2.2.1 = decide (k.lm = .mono)⌝ ∗
    histInv γr.1 γr.2.1 k ∗ reqInv γr.2.2.2.2.1 k)

instance histInv_persistent (γ δ : GName) (k : KVNames) : Persistent (histInv (GF := GF) γ δ k) := by
  unfold histInv; infer_instance

instance reqInv_persistent (γ : GName) (k : KVNames) : Persistent (reqInv (GF := GF) γ k) := by
  unfold reqInv; infer_instance

instance stable_persistent (γl : GName) (k : KVNames) : Persistent (stable (GF := GF) γl k) := by
  unfold stable histInv reqInv; infer_instance
end global

variable [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
  [pkg : go_etcd_io.etcd.server.v3.lease.Assumptions]

theorem at_idx (γl : GName) (γr : lease.LessorRdNames) (i : Nat) (σ : lease.LSnap) :
    lease.lessorPinR (GF := GF) γl γr ∗ lease.lessorAt γl i σ ⊢ monoListIdxOwn γr.1 i σ := by
  unfold lease.lessorAt
  iintro ⟨#Hp, %r, #Hq, #Hi⟩
  ihave %he := lease.lessorPinR_agree γl γr r $$ [$Hp $Hq]
  subst r; iexact Hi

theorem histInv_ok (γl : GName) (γr : lease.LessorRdNames) (k : KVNames) (hm : k.lm ≠ .none) :
    lease.lessorPinR (GF := GF) γl γr ∗ histInv γr.1 γr.2.1 k ⊢ lease.lessorHistOk γl := by
  unfold histInv lease.lessorHistOk
  iintro ⟨#Hp, #Hinv⟩ !> %i %j %n %σ %ρ %τ %id %hf #Hi #Hj #Hn
  ihave #Hi := at_idx γl γr i σ $$ [$Hp $Hi]
  ihave #Hj := at_idx γl γr j ρ $$ [$Hp $Hj]
  ihave #Hn := at_idx γl γr n τ $$ [$Hp $Hn]
  have hmask : (↑viewN : CoPset) ⊆ ⊤ \ ↑lease.lessorSlotN :=
    mask_ndot_ne' nroot "member_lease_view" "lessor_slot" (by decide)
  iinv Hinv with ⟨%L, >%hv, >#HL, >#Hcap, >Ha⟩ Hcl
  ihave %hi := mono_list_auth_idx_lookup γr.1 1 _ _ _ $$ Ha Hi
  ihave %hj := mono_list_auth_idx_lookup γr.1 1 _ _ _ $$ Ha Hj
  ihave %hn := mono_list_auth_idx_lookup γr.1 1 _ _ _ $$ Ha Hn
  imod Hcl $$ [Ha] with -
  · inext; iexists L; iframe HL Hcap Ha; ipureintro; exact hv
  imodintro; ipureintro; exact absent_stays k hm L hv i j n σ ρ τ id hf hi hj hn

theorem histInv_extend (γ δ : GName) (k : KVNames) (L : List EntryModel) (hv : validLog k L)
    (E : CoPset) (hE : ↑viewN ⊆ E) :
    histInv (GF := GF) γ δ k ∗ monoListLbOwn k.rlog L ∗ monoNatLbOwn δ L.length ⊢ |={E}=> monoListLbOwn γ (history k L) := by
  unfold histInv
  iintro ⟨#Hi, #HL, #Hnew⟩
  iinv Hi with ⟨%M, >%hm, >#HM, >#Hcap, >Hh⟩ Hcl
  ihave %hc := mono_list_lb_valid k.rlog M L $$ HM HL
  rcases hc with h | h
  · imod monoListAuthOwn_update _ (history_prefix k h) $$ Hh with ⟨Hh, #Hlb⟩
    imod Hcl $$ [Hh] with -
    · inext; iexists L; iframe HL Hnew Hh; ipureintro; exact hv
    imodintro; iexact Hlb
  · ihave #Hlb := monoListLbOwn_get γ 1 _ $$ Hh
    imod Hcl $$ [Hh] with -
    · inext; iexists M; iframe HM Hcap Hh; ipureintro; exact hm
    imodintro
    iapply monoListLbOwn_le _ (history_prefix k h) $$ Hlb

theorem stable_at (γl : GName) (k : KVNames) (L : List EntryModel) (hv : validLog k L)
    (E : CoPset) (hE : ↑viewN ⊆ E) :
    stable (GF := GF) γl k ∗ monoListLbOwn k.rlog L ∗ seen γl L.length ⊢ |={E}=> lease.lessorAt γl L.length (snap k L) := by
  unfold stable lease.lessorAt
  iunfold seen
  iintro ⟨⟨%γr, #Hp, -, #Hi, -⟩, #HL, %r, #Hq, #Hnew⟩
  ihave %he := lease.lessorPinR_agree γl γr r $$ [$Hp $Hq]
  subst r
  imod histInv_extend γr.1 γr.2.1 k L hv E hE $$ [$Hi $HL $Hnew] with #Hlb
  imodintro; iexists γr; iframe Hp
  iapply monoListIdxOwn_get L.length (snap k L) (by simpa using history_get k L L.length (Nat.le_refl _)) $$ Hlb

/-- Only the history name, mode and request map are read through the
service. The remaining fields of the pin have no physical interpretation. -/
def viewNames (h r δ : GName) (k : KVNames) : lease.LessorRdNames :=
  (h, δ, decide (k.lm = .mono), h, r, h, h, h, h, h, h, h, ⟨h,h,h,h,h,h,h,h,h,h⟩)

theorem stable_init (γl : GName) (k : KVNames) (hm : k.lm ≠ .none) :
    ghostMapAuth (GF := GF) γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl ⊢
      |={⊤}=> stable γl k ∗ member γl k [] := by
  iintro ⟨Hhalf, #Hslot⟩
  imod mono_list_own_alloc (GF := GF) (history k []) with ⟨%h, Ha, -⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := w64) with ⟨%r, Hr⟩
  imod monoListLbOwn_nil (GF := GF) (A := EntryModel) k.rlog with #HL
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%δ, Hδ, #H0⟩
  let γr := viewNames h r δ k
  ihave Hi : iprop(|={⊤}=> histInv (GF := GF) γr.1 γr.2.1 k) $$ [Ha]
  · unfold histInv
    iapply inv_alloc; inext; iexists []; iframe HL
    isplitr
    · ipureintro; constructor
      · intro _ e he; cases he
      · intro _; exact List.nodup_nil
    rw [show γr.1 = h from rfl, show γr.2.1 = δ from rfl]
    iframe Ha; iexact H0
  imod Hi with #Hi
  ihave Hj : iprop(|={⊤}=> reqInv (GF := GF) γr.2.2.2.2.1 k) $$ [Hr]
  · unfold reqInv
    iapply inv_alloc; inext; iexists (∅ : GMap w64 w64)
    isplitl [Hr]
    · rw [show γr.2.2.2.2.1 = r from rfl]; iexact Hr
    iintro !> %id %ttl %he; cases he
  imod Hj with #Hj
  iunfold lease.lessorSlot at Hslot
  iinv Hslot with Hsb Hclose
  have hmask : (↑lease.lessorSlotN : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  icases Hsb with (>Hh2 | Hpub)
  rotate_left
  · icases Hpub with ⟨-, >Hp'⟩
    icases Hp' with ⟨%r', #Hp'⟩
    iexfalso
    iapply lease.lessorPinR_not_empty γl r' (1 : Qp).half
    iframe Hhalf Hp'
  ihave Hla : iprop(ghostMapAuth (GF := GF) γl 1 (∅ : GMap Bool lease.LessorGV)) $$ [Hhalf Hh2]
  · iapply (ghostMapAuth_halves γl (∅ : GMap Bool lease.LessorGV)).2; iframe Hhalf Hh2
  imod (ghost_map_insert_persist (GF := GF) (m := (∅ : GMap Bool lease.LessorGV)) false
    (Sum.inl (null, h, r, γr) : lease.LessorGV) rfl) $$ Hla with ⟨-, #Hp⟩
  ihave #Hpin : lease.lessorPinR (GF := GF) γl γr $$ []
  · iunfold lease.lessorPinR; iexists null, h, r; iunfold lease.lessorPinAll; iexact Hp
  ihave #Hok := histInv_ok γl γr k hm $$ [$Hpin $Hi]
  imod Hclose $$ [] with -
  · inext; iright; iframe Hok; iexists γr; iexact Hpin
  imodintro; isplitr [Hδ]
  · iunfold stable; iexists γr; iframe Hpin Hi Hj; ipureintro; rfl
  iunfold member; iexists γr; iframe Hpin HL; rw [show γr.2.1 = δ from rfl]; iexact Hδ

/-- Record the requested TTL once. Replies from different generations
agree because they were computed at comparable prefixes of the same log. -/
theorem reqInv_record (γ : GName) (k : KVNames) (L : List EntryModel)
    (hr : k.lm = .revocable) (hv : validLog k L) (id t : w64) (ht : (id,t) ∈ kvLeases k L)
    (E : CoPset) (hE : ↑viewN ⊆ E) :
    reqInv (GF := GF) γ k ∗ monoListLbOwn k.rlog L ⊢ |={E}=> id ↪[γ]□ t := by
  unfold reqInv
  iintro ⟨#Hi, #HL⟩
  iinv Hi with ⟨%R, >Ha, #Hrel⟩ Hcl
  cases he : R.lookup id with
  | none =>
    imod ghost_map_insert_persist id t he $$ Ha with ⟨Ha, #Ht⟩
    imod Hcl $$ [Ha] with -
    · inext; iexists R.insert id t; iframe Ha
      iintro !> %x %y %hxy
      by_cases h : id = x
      · subst x
        rw [GMap.lookup_insert_eq] at hxy
        cases hxy
        iframe Ht; iexists L; iframe HL; ipureintro; exact ⟨hv, ht⟩
      · rw [GMap.lookup_insert_ne _ _ h] at hxy
        iapply Hrel $$ %x %y %hxy
    imodintro; iexact Ht
  | some u =>
    ihave Hrel' := Hrel
    imod Hrel' $$ %id %u %he with ⟨#Hu, %M, #HM, %hm⟩
    ihave %hc := mono_list_lb_valid k.rlog M L $$ HM HL
    have heq : u = t := hc.elim (fun h => ttl_agree k h hv hr hm.2 ht)
      (fun h => (ttl_agree k h hm.1 hr ht hm.2).symm)
    subst u
    imod Hcl $$ [Ha] with -
    · inext; iexists R; iframe Ha Hrel
    imodintro; iexact Hu

theorem stable_grant (γl : GName) (k : KVNames) (L : List EntryModel) (hv : validLog k L)
    (hm : k.lm = .mono) (id : w64) (hi : id ∈ (kvLeases k L).ids)
    (E : CoPset) (hE : ↑viewN ⊆ E) :
    stable (GF := GF) γl k ∗ monoListLbOwn k.rlog L ∗ seen γl L.length ⊢
      |={E}=> lease.leaseGrantedAt γl L.length id := by
  iintro ⟨#Hs, #HL, #Hseen⟩
  imod stable_at γl k L hv E hE $$ [$Hs $HL $Hseen] with #Hat
  iunfold stable at Hs
  icases Hs with ⟨%γr, #Hp, %hm', -⟩
  imodintro; iunfold lease.leaseGrantedAt
  isplitr
  · iunfold lease.lessorModeIs; iexists γr; iframe Hp; ipureintro
    rw [hm', hm]; rfl
  iexists snap k L; iframe Hat; ipureintro; exact (snap_mem k L id).mpr hi

theorem stable_grant_live (γl : GName) (k : KVNames) (L : List EntryModel) (hv : validLog k L)
    (hr : k.lm = .revocable) (id t : w64) (ht : (id,t) ∈ kvLeases k L)
    (E : CoPset) (hE : ↑viewN ⊆ E) :
    stable (GF := GF) γl k ∗ monoListLbOwn k.rlog L ∗ seen γl L.length ⊢ |={E}=>
      (∃ l : Loc, lease.leaseLiveFrom γl L.length id l) ∗ lease.leaseReqIs γl id t := by
  iintro ⟨#Hs, #HL, #Hseen⟩
  imod stable_at γl k L hv E hE $$ [$Hs $HL $Hseen] with #Hat
  iunfold stable at Hs
  icases Hs with ⟨%γr, #Hp, -, -, #Hr⟩
  imod reqInv_record _ k L hr hv id t ht E hE $$ [$Hr $HL] with #Ht
  imodintro; isplitr
  · iexists null; iunfold lease.leaseLiveFrom; iexists L.length, snap k L; iframe Hat
    ipureintro
    exact ⟨Nat.le_refl _, (idMap_lookup _ _).mpr (List.mem_map.2 ⟨_, ht, rfl⟩)⟩
  iunfold lease.leaseReqIs; iexists γr; iframe Hp Ht

/-- Update the member's floor before publishing an observation. A late reply
for an earlier prefix reuses the floor already established. -/
theorem member_observe (γl : GName) (k : KVNames) (H L : List EntryModel) :
    member (GF := GF) γl k H ∗ monoListLbOwn k.rlog L ⊢ |==> (
      seen γl L.length ∗ ∃ P, member γl k P ∗ ⌜(P = H ∧ L <+: H) ∨ (P = L ∧ H <+: L)⌝) := by
  unfold member seen
  iintro ⟨⟨%γr, #Hp, #HH, Ha⟩, #HL⟩
  ihave %hc := mono_list_lb_valid k.rlog H L $$ HH HL
  rcases hc with h | h
  · imod mono_nat_own_update _ h.length_le $$ Ha with ⟨Ha, #Hlb⟩
    imodintro; isplitr
    · iexists γr; iframe Hp Hlb
    iexists L; isplitl
    · iexists γr; iframe Hp HL Ha
    ipureintro; exact Or.inr ⟨rfl, h⟩
  · ihave #Hlb := monoNatLbOwn_get γr.2.1 1 H.length $$ Ha
    imodintro; isplitr
    · iexists γr; iframe Hp; iapply monoNatLbOwn_le _ h.length_le $$ Hlb
    iexists H; isplitl
    · iexists γr; iframe Hp HH Ha
    ipureintro; exact Or.inl ⟨rfl, h⟩

theorem member_seen (γl : GName) (k : KVNames) (H : List EntryModel) (i : Nat) :
    member (GF := GF) γl k H ∗ seen γl i ⊢ member γl k H ∗ ⌜i ≤ H.length⌝ := by
  unfold member seen
  iintro ⟨⟨%γr, #Hp, #HH, Ha⟩, %r, #Hq, #Hlb⟩
  ihave %he := lease.lessorPinR_agree γl γr r $$ [$Hp $Hq]
  subst r
  ihave %hi := monoNatLbOwn_valid γr.2.1 1 _ _ $$ Ha Hlb
  isplitl
  · iexists γr; iframe Hp HH Ha
  ipureintro; exact hi.2

theorem stable_lb (γl : GName) (k : KVNames) (i : Nat) (E : CoPset) (hE : ↑viewN ⊆ E) :
    stable (GF := GF) γl k ∗ lease.lessorLb γl i ⊢ |={E}=> seen γl i := by
  unfold stable lease.lessorLb seen histInv
  iintro ⟨⟨%γr, #Hp, -, #Hi, -⟩, %r, %hs, #Hq, #Hlb, %hi⟩
  ihave %he := lease.lessorPinR_agree γl γr r $$ [$Hp $Hq]
  subst r
  iinv Hi with ⟨%M, >%hm, >#HM, >#Hcap, >Hh⟩ Hcl
  ihave %hc := mono_list_auth_lb_valid γr.1 1 _ _ $$ Hh Hlb
  imod Hcl $$ [Hh] with -
  · inext; iexists M; iframe HM Hcap Hh; ipureintro; exact hm
  have h := hc.2.length_le
  rw [history_length] at h
  imodintro; iexists γr; iframe Hp
  iapply monoNatLbOwn_le i (by omega : i ≤ M.length) $$ Hcap

end Perennial.EtcdGrove.etcd_dist.leaseview
