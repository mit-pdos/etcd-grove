/-
**The time-to-live response's lemmas** (lease timing S5, 2026-12-06): the freezes and size bound of the
response `&pb.LeaseTimeToLiveResponse{Header: &pb.ResponseHeader{}, ID, TTL, GrantedTTL, Keys}` and the read-only
range loop of its keys' conversion. Moved unchanged out of `leaseHandler__ServeHTTP.lean`, whose handler built
that response until the lease-timing fix moved it into the server's `leaseTimeToLiveAsPrimary` (whose proof
can import a defs module, not a proof). Lean-first (#85).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponse
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section loop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A range loop over a slice the loop only reads** (a copy of `bootstrapRaftFromCluster.lean`'s,
itself of `Proof/k8s_io/api/DeepCopyBase.lean`'s `wp_slice_for_range`): the keys' conversion. -/
theorem leasehttp.wp_slice_for_range_ro {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    (t : go.GoType) [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac)
    (body : GoFunc) (P : Nat → IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗ sl ↦*{dq} vs -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, ⌜bv = executeVal⌝ ∗ P (i + 1) ∗ sl ↦*{dq} vs }}) -∗
    (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P j ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ :
      IProp GF) $$ [i HP Hs HΦ]
  · iexists 0
    iframe
    ipureintro; omega
  wp_for Hinv
  by_cases hj : j < vs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := t) sl (sint.Z (W64 (j : Int))) vs dq x h0) $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP Hs)
    iintro %bv ⟨%hbv, HP, Hs⟩
    subst hbv
    iapply wp_for_post_do
    wp_auto
    iframe
    iexists (j + 1)
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    rw [hw]
    have hj1 : j + 1 ≤ vs.length := hj
    iframe
    ipureintro; exact hj1
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    iapply HΦ $$ HP Hs

theorem leasehttp.set_mid {α : Type} (pre : List α) (k : Nat) (z p : α) :
    (pre ++ List.replicate (k + 1) z).set pre.length p = (pre ++ [p]) ++ List.replicate k z := by
  rw [List.replicate_succ, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
  simp

end loop

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **An empty `&pb.ResponseHeader{}`, frozen** (the time-to-live response's header). -/
theorem leasehttp.emptyHdr_freeze (l : Loc) (E : CoPset) :
    (l ↦ (zero_val go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader) : IProp GF) ⊢
      |={E}=> EtcdPb.hdrRoC l ⟨0, 0, 0, 0, 0, []⟩ := by
  iintro Hl
  iapply EtcdPb.hdrDecSt_freeze l _ (ufWire_nil _) E
  unfold EtcdPb.hdrDecSt
  iexists _
  iframe Hl
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  isplitr
  · iapply ownSlice_nil
  iapply ownSliceCap_nil

/-- **The handler's time-to-live response, frozen** (`&pb.LeaseTimeToLiveResponse{Header:
&pb.ResponseHeader{}, ID, TTL, GrantedTTL}`, its header frozen first, `Keys` set to frozen slices of
`ks`). -/
theorem leasehttp.ttlResp_freezeK (l ph : Loc) (hd : EtcdPb.HdrC) (ss : List GoSlice)
    (ks : List (List w8))
    (v : go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse) (E : CoPset)
    (hH : v.Header' = ph) (hU : v.unknownFields' = slice.nil) :
    (l ↦ v ∗ EtcdPb.hdrRoC ph hd ∗ v.Keys' ↦*□ ss ∗ EtcdPb.keysFz ss ks : IProp GF) ⊢
      |={E}=> EtcdPb.leaseTTLRespRoC l ⟨some hd, v.ID', v.TTL', v.GrantedTTL', ks, []⟩ := by
  iintro ⟨Hl, #Hh, #Hks, #Hkz⟩
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨state, Header, ID, TTL, GTTL, Keys, unknownFields, sizeCache, -⟩
  rw [hU]
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse l v.state' v.sizeCache'
    slice.nil [] E (ufWire_nil _) $$ [state sizeCache unknownFields Hnil] with #Hpb
  · iframe
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #Header
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #ID
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ TTL with #TTL
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ GTTL with #GTTL
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Keys with #Keys
  imodintro
  unfold EtcdPb.leaseTTLRespRoC EtcdPb.leaseTTLRespSubs
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists v.Header', v.Keys', ss
    iframe Header ID TTL GTTL Keys Hks Hkz
    rw [hH]; simp only [EtcdPb.optHdr]; iexact Hh
  isplitr
  · iexact Hpb
  ipureintro; exact ufWire_nil _

/-- **The handler's time-to-live response without keys, frozen** (`ttlResp_freezeK` at no keys). -/
theorem leasehttp.ttlResp_freeze (l ph : Loc) (hd : EtcdPb.HdrC)
    (v : go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse) (E : CoPset)
    (hH : v.Header' = ph) (hK : v.Keys' = slice.nil) (hU : v.unknownFields' = slice.nil) :
    (l ↦ v ∗ EtcdPb.hdrRoC ph hd : IProp GF) ⊢
      |={E}=> EtcdPb.leaseTTLRespRoC l ⟨some hd, v.ID', v.TTL', v.GrantedTTL', [], []⟩ := by
  iintro ⟨Hl, #Hh⟩
  iapply leasehttp.ttlResp_freezeK l ph hd [] [] v E hH hU
  iframe Hl Hh
  isplitr
  · rw [hK]; iapply ownSlice_nil
  unfold EtcdPb.keysFz; iapply (BigSepL2.bigSepL2_nil).2; iempintro

/-- The handler's internal response without keys: a few varints (`proto.Marshal`'s bound). -/
theorem leasehttp.intResp_size (i x t : w64) :
    EtcdPb.leaseIntRespSize ⟨some ⟨some ⟨0, 0, 0, 0, 0, []⟩, i, x, t, [], []⟩, []⟩ < 2 ^ 48 := by
  have hv : ∀ y : w64, EtcdPb.varSize y ≤ 11 := fun y => by
    unfold EtcdPb.varSize
    split
    · omega
    · have h1 : uint.nat y < 2 ^ 64 := by unfold uint.nat; word
      have := varintSize_le_of_lt128 9 (uint.nat y) (Nat.lt_of_lt_of_le h1 (by decide))
      omega
  have h0 : EtcdPb.varSize (0 : w64) = 0 := by unfold EtcdPb.varSize; simp
  have hs : ∀ n : Nat, n < 128 → varintSize n ≤ 1 := fun n hn =>
    varintSize_le_of_lt128 0 n (by simpa using hn)
  unfold EtcdPb.leaseIntRespSize EtcdPb.leaseTTLRespSize EtcdPb.hdrSize
  simp only [Option.map_some, EtcdPb.optLenSize, h0, List.length_nil, EtcdPb.bytesRepSize,
    List.map_nil, List.sum_nil, Nat.add_zero]
  have := hv i; have := hv x; have := hv t
  have := hs 0 (by decide)
  have := hs (1 + varintSize 0 + EtcdPb.varSize i + EtcdPb.varSize x + EtcdPb.varSize t) (by omega)
  omega

end lemmas

end EtcdGrove
end Perennial
