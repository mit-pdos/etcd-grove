/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/leasehttp/leaseHandler__ServeHTTP.lean`. Lean-first
(#85, 2026-12-04). Takes the net/http boundary's specs (`MaxBytesReader_spec`, `ReqBodyClose_spec`,
`bodyRead_spec`'s typed errors: #85 R4, pending approval) as callee hypotheses.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.leaseHandler__ServeHTTP
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Renew
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Lookup
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__Remaining
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__TTL
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__Keys
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__Demoted
public import Spec.time.Duration__Seconds
public import Spec.errors.Is
public import Spec.io.ReadAllScratch
public import Spec.google_golang_org.protobuf.proto.UnmarshalPb
public import Spec.google_golang_org.protobuf.proto.MarshalPb
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveResponse
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalRequest
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalResponse
public import Perennial.Spec.errors.AsType
public import Perennial.Proof.fmt.Results
public import Perennial.Proof.time.Link
import Proof.FloatToInt

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease.leasehttp

section loop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A range loop over a slice the loop only reads** (a copy of `bootstrapRaftFromCluster.lean`'s,
itself of `Proof/k8s_io/api/DeepCopyBase.lean`'s `wp_slice_for_range`): the keys' conversion. -/
private theorem leasehttp.wp_slice_for_range_ro {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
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

private theorem leasehttp.set_mid {α : Type} (pre : List α) (k : Nat) (z p : α) :
    (pre ++ List.replicate (k + 1) z).set pre.length p = (pre ++ [p]) ++ List.replicate k z := by
  rw [List.replicate_succ, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
  simp

end loop

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasehttp.Assumptions]

/-- **The handler's keep-alive response, frozen** (`&pb.LeaseKeepAliveResponse{ID: id, TTL: ttl}`, its
`Header` and unknown fields nil): `proto.Marshal`'s argument. -/
theorem leasehttp.keepAliveResp_freeze (l : Loc) (v : go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse)
    (E : CoPset) (hH : v.Header' = null) (hU : v.unknownFields' = slice.nil) :
    (l ↦ v : IProp GF) ⊢ |={E}=> EtcdPb.leaseKeepAliveRespRoC l ⟨none, v.ID', v.TTL', []⟩ := by
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨state, Header, ID, TTL, unknownFields, sizeCache, -⟩
  rw [hU]
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse l v.state' v.sizeCache'
    slice.nil [] E (ufWire_nil _) $$ [state sizeCache unknownFields Hnil] with #Hpb
  · iframe
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #Header
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #ID
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ TTL with #TTL
  imodintro
  unfold EtcdPb.leaseKeepAliveRespRoC EtcdPb.leaseKeepAliveRespSubs
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists v.Header'
    iframe Header ID TTL
    simp only [EtcdPb.optHdr]
    ipureintro; exact hH
  isplitr
  · iexact Hpb
  ipureintro; exact ufWire_nil _

/-- The keep-alive response's size: at most two varints (`proto.Marshal`'s bound). -/
theorem leasehttp.keepAliveResp_size (x t : w64) :
    EtcdPb.leaseKeepAliveRespSize ⟨none, x, t, []⟩ < 2 ^ 48 := by
  have hv : ∀ y : w64, EtcdPb.varSize y ≤ 11 := fun y => by
    unfold EtcdPb.varSize
    split
    · omega
    · have h1 : uint.nat y < 2 ^ 64 := by unfold uint.nat; word
      have := varintSize_le_of_lt128 9 (uint.nat y)
        (Nat.lt_of_lt_of_le h1 (by decide))
      omega
  unfold EtcdPb.leaseKeepAliveRespSize
  simp only [Option.map_none, EtcdPb.optLenSize, List.length_nil]
  have := hv x; have := hv t
  omega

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

/-- **The handler's internal response, frozen** (`&leasepb.LeaseInternalResponse{LeaseTimeToLiveResponse:
...}`, its time-to-live response frozen first): `proto.Marshal`'s argument. -/
theorem leasehttp.intResp_freeze (l p : Loc) (o : EtcdPb.LeaseTTLRespC)
    (v : go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse) (E : CoPset)
    (hP : v.LeaseTimeToLiveResponse' = p) (hU : v.unknownFields' = slice.nil) :
    (l ↦ v ∗ EtcdPb.leaseTTLRespRoC p o : IProp GF) ⊢
      |={E}=> EtcdPb.leaseIntRespRoC l ⟨some o, []⟩ := by
  iintro ⟨Hl, #Ho⟩
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨state, LTR, unknownFields, sizeCache, -⟩
  rw [hU]
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse l v.state' v.sizeCache'
    slice.nil [] E (ufWire_nil _) $$ [state sizeCache unknownFields Hnil] with #Hpb
  · iframe
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ LTR with #LTR
  imodintro
  unfold EtcdPb.leaseIntRespRoC EtcdPb.leaseIntRespSubs
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists v.LeaseTimeToLiveResponse'
    iframe LTR
    rw [hP]; simp only [EtcdPb.optTtlResp]; iexact Ho
  isplitr
  · iexact Hpb
  ipureintro; exact ufWire_nil _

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

/-- The handler's internal response with keys `kb`: below `2^48` when the keys' records are below
`2^47` (`Keys: true`; what is left to bound is `bytesRepSize kb`, the keys' records). -/
theorem leasehttp.intResp_size_keys (i x t : w64) (kb : List (List w8))
    (hk : EtcdPb.bytesRepSize kb < 2 ^ 47) :
    EtcdPb.leaseIntRespSize ⟨some ⟨some ⟨0, 0, 0, 0, 0, []⟩, i, x, t, kb, []⟩, []⟩ < 2 ^ 48 := by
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
  simp only [Option.map_some, EtcdPb.optLenSize, h0, List.length_nil, Nat.add_zero]
  have := hv i; have := hv x; have := hv t
  have := hs 0 (by decide)
  have e47 : (2 : Nat) ^ 47 = 140737488355328 := by rfl
  have e48 : (2 : Nat) ^ 48 = 281474976710656 := by rfl
  have e8 : (128 : Nat) ^ (7 + 1) = 72057594037927936 := by rfl
  have hb := varintSize_le_of_lt128 7
    (1 + varintSize 0 + EtcdPb.varSize i + EtcdPb.varSize x + EtcdPb.varSize t +
      EtcdPb.bytesRepSize kb) (by rw [e8]; omega)
  rw [e48]
  omega

set_option maxHeartbeats 4000000 in
-- the keys' loop is proved by `leasehttp.wp_slice_for_range_ro`, at the `slice.forRange` it is about
attribute [-instance] pure_wp_slice_for_range in
theorem leasehttp.leaseHandler.ServeHTTP.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hRespHeader : http.RespHeader_spec (GF := GF))
    (hHeaderSet : http.HeaderSet_spec (GF := GF))
    (hError : ∀ H : http.HttpNet GF, http.Error_spec H)
    (hWrite : ∀ H : http.HttpNet GF, http.respWrite_spec H)
    (hBodyRead : http.bodyRead_spec (GF := GF))
    (hMBR : http.MaxBytesReader_spec (GF := GF))
    (hClose : http.ReqBodyClose_spec (GF := GF))
    (hRA : io.ReadAllScratch.spec (GF := GF) (hG := hG))
    (hAsType : errors.AsType.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hUnm : proto.UnmarshalPb.spec (GF := GF) (hG := hG))
    (hMar : proto.MarshalPb.spec (GF := GF) (hG := hG))
    (hKAq : PbCodecOk (EtcdPb.pbLeaseKeepAliveReqC (GF := GF)))
    (hKAp : PbCodecOk (EtcdPb.pbLeaseKeepAliveRespC (GF := GF)))
    (hKIq : PbCodecOk (EtcdPb.pbLeaseIntReqC (GF := GF)))
    (hKIp : PbCodecOk (EtcdPb.pbLeaseIntRespC (GF := GF)))
    (hRenew : lease.lessor.Renew.spec (GF := GF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (hRem : lease.Lease.Remaining.spec (GF := GF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (hKeys : lease.Lease.Keys.spec (GF := GF) (hG := hG))
    (hDem : lease.Lease.Demoted.spec (GF := GF) (hG := hG))
    (hSec : time.Duration.Seconds.spec (GF := GF) (hG := hG)) :
    leasehttp.leaseHandler.ServeHTTP.spec (GF := GF) (hG := hG) := by
  intro H a γl h wi r R γk rd Hhost Hpath Hproto
  iintro #Hpkg #Hh #HR #Hrq Hbody Hw Hhd %hfl Htok
  iunfold leasehttp.leaseHandlerOk at Hh
  icases Hh with ⟨%hv, %lp, #Hhv, %Hl, #Hinv, #Hpool, #Hwc, %Hb⟩
  rw [method_unfold (t := go.GoType.PointerType leaseHandler.ty) (m := go!"ServeHTTP")]
  wp_pures
  ihave #HR0 := HR
  iunfold http.reqAt at HR
  icases HR with ⟨#HMeth, ⟨%u, #HU, #HUP⟩, -, -, #HB, %Hrdnn⟩
  iStructNamed Hhv
  wp_auto
  wp_apply wp_with_defer as %defer defer
  have Hresp : ∀ st w, st ∈ leasehttp.leaseErrStatuses → ⊢ (H.proto a).resp R γk st w :=
    fun st w hst => (Hproto R Hpath).2.1 γk st w hst
  have Hrh0 : (H.proto a).rhdr R [] := (Hproto R Hpath).2.2.2.2.1
  cases rd with
  | nil => exact absurd rfl Hrdnn
  | ok ri =>
  wp_if_destruct
  · -- a `POST`: `defer r.Body.Close()`, then the body, read whole through `MaxBytesReader`
    ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
    · iPkgInit
    ihave #Heof0 := io.eof_of_init $$ Hio
    iunfold errors.newVar at Heof0
    icases Heof0 with ⟨%xe, #Heof, -⟩
    -- (lease 7(b)) the body's reader at the error predicate with `EOF` only at the whole body
    ihave #Hrk := http.bodyReader_readerOkUntilEOF hBodyRead ri R
      (interface.mkOk (go.GoType.PointerType errors.errorString.ty) #xe) $$ [Heof]
    · unfold http.ioEOF; iexact Heof
    ihave #Hro := http.readerOkUntil_mono io.keepOut io.scratchOut _ _ _ _ io.keepOut_scratchOut $$ Hrk
    wp_apply hMBR (GoInterface.ok wi) ri (http.bodyReader (GoInterface.ok ri) R)
        (fun r => iprop(http.bodyReader (GoInterface.ok ri) R r ∨ http.bodyFailed (GoInterface.ok ri) R r))
        (fun r e => iprop(http.mbErrTree e ∗
          ⌜e = interface.mkOk (go.GoType.PointerType errors.errorString.ty) #xe → r = R.body⌝))
        (W64 65536) [] $$ [$Hro $Hbody $Hhd]
      as %lr ⟨%S', %HS'b, #Hlr, HS', #Hback⟩
    · iintro !> %r0 %e0 ⟨He, -⟩; iexact He
    have hbnd : ∀ r', S' r' ⊢ ⌜r'.length < 2 ^ 60⌝ := fun r' =>
      (HS'b r').trans (pure_mono (fun h => by
        have : sint.nat (W64 65536) = 65536 := rfl
        omega))
    wp_apply hRA lr S' _ [] _ hbnd $$ [$HS'] as %sl %err ⟨%ys, Hsl, HS', Hres⟩
    · iframe #
    -- the body's reader and the header map back (`Connection: close` set if the limit was hit)
    ihave ⟨%r', %hs', %Hpre', Hbody, Hhd, %Hhs'⟩ := Hback $$ HS'
    -- (the body's reader, or failed after a `Read`: what `Close` takes)
    ihave Hbody : iprop(http.bodyReader (GoInterface.ok ri) R r' ∨
        http.bodyFailed (GoInterface.ok ri) R r') $$ [Hbody]
    · icases Hbody with (Hb | Hb)
      · ileft; iexact Hb
      · iexact Hb
    have Hrdy : (H.proto a).rhdr R hs' ∧ http.respHdrsOk hs' := by
      rcases Hhs' with rfl | rfl
      · exact ⟨Hrh0, http.respHdrsOk_nil⟩
      · refine ⟨(Hproto R Hpath).2.2.2.2.2.2.1 _ Hrh0, ?_⟩
        exact http.respHdrsOk_hdrSet _ _ _ http.respHdrsOk_nil (by decide) (by decide)
    icases Hres with (⟨%Herr, #HEe⟩ | ⟨%Herr, #HEe⟩)
    -- (lease 7(b)) read whole (`EOF`): the bytes are the body
    all_goals icases HEe with ⟨#HEe, #HEof⟩
    · -- the body read whole: the `switch` on the path
      subst Herr
      ihave Hlh : (go_etcd_io.etcd.server.v3.lease.leasehttp.leasehttpInit : IProp GF) $$ []
      · iapply isPkgInit_access $$ Hpkg
      icases Hlh with ⟨#HLP, #HLIP, ⟨%dT, #HdT⟩, #HErrT⟩
      wp_auto
      wp_if_destruct
      · -- `LeasePrefix`: a keep-alive
        ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
        · iPkgInit
        -- `proto.Unmarshal(b, &lreq)`
        have hU := hUnm EtcdPb.pbLeaseKeepAliveReqC hKAq sl ys (DFrac.own 1) lreq_ptr
        simp only [EtcdPb.pbLeaseKeepAliveReqC_ty, EtcdPb.pbLeaseKeepAliveReqC_blank] at hU
        wp_apply hU $$ [$Hsl $lreq] as %uerr ⟨Hsl, -, Hdec⟩
        cases uerr with
        | ok ue =>
          -- not a request: `400`
          wp_auto
          wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
          · isplitr
            · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
            isplitr
            · ipureintro; decide
            simp only [http.hdrsReady]
            iexists hs'; iframe; ipureintro; exact Hrdy
          try wp_auto
          wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
          iframe Htok
          unfold http.handlerDone; ileft; iexists _, _; iexact Hw
        | nil =>
        ihave ⟨%c, Hc, -⟩ := Hdec $$ %rfl
        -- `select { case <-h.waitch(): case <-time.After(applyTimeout): 408 }`
        iunfold leasehttp.waitchOk at Hwc
        wp_auto_lc 2
        wp_apply Hwc as %wch ⟨%Qw, #Hwch⟩
        icases leasehttp.waitBcast_receive _ _ $$ Hwch with ⟨%γw, #Hwc1, #Hwr⟩
        try wp_auto
        wp_apply (time.After.spec_pkgInit time.wp_After _) as %tch %γa #Htch
        try wp_auto
        wp_apply_core chan.wp_select_blocking
        iapply BigAndL.bigAndL_cons.2
        isplit
        · simp only [chan.blockingClausePre]
          iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, wch, γw
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact Hwc1
          iapply Hwr
          iintro -
          -- `ttl, rerr := h.l.Renew(lease.LeaseID(lreq.ID))`
          ihave #Plz : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
          · iPkgInit
          ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
          · iapply isPkgInit_access $$ Plz
          icases Hli with ⟨#HNF, -, -, -, -, -, -, -, -, -, #HNP⟩
          iunfold EtcdPb.leaseKeepAliveReqOwnC at Hc
          iunfold EtcdPb.leaseKeepAliveReqOwnAt at Hc
          icases Hc with ⟨%sc, %qv, Hq, Hqv, %Hsc⟩
          iStructNamed Hq
          wp_auto
          rw [Hl]
          wp_auto
          wp_apply hRenew lp γl qv.ID' $$ [$Htok] as %ttl %rerr ⟨Htok, Hres⟩
          · iframe #; ipureintro; exact Hb
          -- its errors, `ErrNotPrimary` and `ErrLeaseNotFound`: leaf errors with an `Error()`
          ihave Hre : iprop(⌜rerr = GoInterface.nil⌝ ∨ ∃ e : GoInterfaceOk, ⌜rerr = GoInterface.ok e ∧
              _root_.Perennial.errors.IsPointerError e ∧ _root_.Perennial.errors.isLeafError e ∧
              methodSet e.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool])⌝ ∗
              ∃ m : GoString, □ ∀ Φ : val → IProp GF, ▷ Φ #m -∗
                WP (App (Val #(methods e.ty go!"Error" e.v)) (Val #())) {{ Φ }}) $$ [Hres]
          · icases Hres with (%Hn | ⟨%e, #He, %Hre⟩ | ⟨%e, #He, %Hre⟩)
            · ileft; ipureintro; exact Hn
            · iright
              iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at HNP
              icases HNP with ⟨%e', #He', %Hp, %m, #Hm⟩
              icombine He He' gives %Heq
              cases Heq
              iexists e; isplitr
              · ipureintro; exact ⟨Hre, Hp.1, Hp.2.1, Hp.2.2.1⟩
              iexists m; iexact Hm
            · iright
              iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at HNF
              icases HNF with ⟨%e', #He', %Hp, %m, #Hm⟩
              icombine He He' gives %Heq
              cases Heq
              iexists e; isplitr
              · ipureintro; exact ⟨Hre, Hp.1, Hp.2.1, Hp.2.2.1⟩
              iexists m; iexact Hm
          icases Hre with (%Hn | ⟨%e, %He, %m, #Hm⟩)
          · subst Hn
            wp_auto
            -- `proto.Marshal(&pb.LeaseKeepAliveResponse{ID: lreq.ID, TTL: ttl})`
            imod leasehttp.keepAliveResp_freeze _ _ ⊤ rfl rfl $$ «$r0» with #Hro'
            have hM := hMar EtcdPb.pbLeaseKeepAliveRespC hKAp «$r0_ptr» ⟨none, qv.ID', ttl, []⟩ trivial
              (leasehttp.keepAliveResp_size _ _)
            simp only [EtcdPb.pbLeaseKeepAliveRespC_ty, EtcdPb.pbLeaseKeepAliveRespC_roC] at hM
            wp_apply hM $$ [] as %d ⟨Hd, -, -⟩
            · iframe #
            try wp_auto
            -- `w.Header().Set("Content-Type", "application/protobuf")`, then `w.Write(v)`
            ihave #Phttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
            · iPkgInit
            wp_apply hRespHeader (GoInterface.ok wi) wi hs' rfl $$ [$Hhd] as %hm ⟨Hhm, Hhback⟩
            try wp_auto
            wp_apply hHeaderSet hm hs' _ _ $$ [$Hhm] as Hhm
            ihave Hhd := Hhback $$ Hhm
            try wp_auto
            wp_apply hWrite H _ wi a R γk none [] d _ _ rfl $$ [$Hw $Hd Hhd] as %n %werr ⟨%k, Hd, Hw, -, -⟩
            · isplitr
              · -- a `200` at `LeasePrefix`, not the time-to-live path
                imodintro; simp only [Option.getD_none, List.nil_append]; iapply (Hproto R Hpath).2.2.1
                first | assumption | exact Eq.symm ‹_›
              simp only [http.hdrsReady]
              iexists _; iframe; ipureintro
              exact ⟨(Hproto R Hpath).2.2.2.2.2.1 _ _ Hrdy.1,
                http.respHdrsOk_hdrSet _ _ _ Hrdy.2 (by decide) (by decide)⟩
            try wp_auto
            wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
            iframe Htok
            unfold http.handlerDone; ileft; iexists _, _; iexact Hw
          · -- `errors.Is(rerr, lease.ErrLeaseNotFound)`: `404`, else `400`, each with `rerr.Error()`
            obtain ⟨Hre, Hptr, Hleaf, HnoIs⟩ := He
            subst Hre
            iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at HNF
            icases HNF with ⟨%eNF, #HeNF, %HpNF, -⟩
            ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
            · iPkgInit
            wp_auto
            wp_apply hIs (· = GoInterface.ok e) (fun _ => False) _ (GoInterface.ok eNF)
                (fun tii h => by cases h; exact HpNF.1)
                (_root_.Perennial.errors.treeTyped_pointer _ _ Hptr) $$ [] as %bis -
            · iframe #
              isplitl
              · iapply _root_.Perennial.errors.errorIsTree_leaf _ (fun _ => False) _ Hleaf HnoIs
              ipureintro; rfl
            wp_if_destruct
            · -- not `ErrLeaseNotFound`: `400`
              try wp_auto
              wp_apply Hm
              wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
              · isplitr
                · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
                isplitr
                · ipureintro; decide
                simp only [http.hdrsReady]
                iexists hs'; iframe; ipureintro; exact Hrdy
              try wp_auto
              wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
              iframe Htok
              unfold http.handlerDone; ileft; iexists _, _; iexact Hw
            · -- `ErrLeaseNotFound`: `404`
              try wp_auto
              wp_apply Hm
              wp_apply hError H _ a R γk _ (W64 404) $$ [$Hw Hhd] as Hw
              · isplitr
                · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
                isplitr
                · ipureintro; decide
                simp only [http.hdrsReady]
                iexists hs'; iframe; ipureintro; exact Hrdy
              try wp_auto
              wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
              iframe Htok
              unfold http.handlerDone; ileft; iexists _, _; iexact Hw
        iapply BigAndL.bigAndL_cons.2
        isplit
        · simp only [chan.blockingClausePre]
          iexists _root_.Perennial.time.Time, inferInstance, inferInstance, inferInstance, inferInstance,
            tch, γa
          isplitr
          · ipureintro; rfl
          isplitr
          · iapply is_bag_is_chan $$ Htch
          iapply bag_recv_au $$ [$Hlc1 $Hlc2] Htch
          inext
          iintro %t -
          -- `http.Error(w, ErrLeaseHTTPTimeout.Error(), 408)`
          iunfold errorsNewVar at HErrT
          icases HErrT with ⟨⟨%xT, #HxT, #HET⟩, -⟩
          wp_auto
          wp_apply HET
          wp_apply hError H _ a R γk _ (W64 408) $$ [$Hw Hhd] as Hw
          · isplitr
            · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
            isplitr
            · ipureintro; decide
            simp only [http.hdrsReady]
            iexists hs'; iframe; ipureintro; exact Hrdy
          try wp_auto
          wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
          iframe Htok
          unfold http.handlerDone; ileft; iexists _, _; iexact Hw
        iapply BigAndL.bigAndL_nil.2
        itrivial
      · wp_if_destruct
        · -- `LeaseInternalPrefix`: a time-to-live
          ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
          · iPkgInit
          -- `proto.Unmarshal(b, &lreq)`
          have hU := hUnm EtcdPb.pbLeaseIntReqC hKIq sl ys (DFrac.own 1) lreq_ptr
          simp only [EtcdPb.pbLeaseIntReqC_ty, EtcdPb.pbLeaseIntReqC_blank] at hU
          wp_apply hU $$ [$Hsl $lreq] as %uerr ⟨Hsl, -, Hdec⟩
          cases uerr with
          | ok ue =>
            -- not a request: `400`
            wp_auto
            wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
            · isplitr
              · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
              isplitr
              · ipureintro; decide
              simp only [http.hdrsReady]
              iexists hs'; iframe; ipureintro; exact Hrdy
            try wp_auto
            wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
            iframe Htok
            unfold http.handlerDone; ileft; iexists _, _; iexact Hw
          | nil =>
          ihave ⟨%c, Hc, %Hcw⟩ := Hdec $$ %rfl
          -- `select { case <-h.waitch(): case <-time.After(applyTimeout): 408 }`
          iunfold leasehttp.waitchOk at Hwc
          wp_auto_lc 2
          wp_apply Hwc as %wch ⟨%Qw, #Hwch⟩
          icases leasehttp.waitBcast_receive _ _ $$ Hwch with ⟨%γw, #Hwc1, #Hwr⟩
          try wp_auto
          wp_apply (time.After.spec_pkgInit time.wp_After _) as %tch %γa #Htch
          try wp_auto
          wp_apply_core chan.wp_select_blocking
          iapply BigAndL.bigAndL_cons.2
          isplit
          · simp only [chan.blockingClausePre]
            iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, wch, γw
            isplitr
            · ipureintro; rfl
            isplitr
            · iexact Hwc1
            iapply Hwr
            iintro -
            iunfold EtcdPb.leaseIntReqOwnC at Hc
            iunfold EtcdPb.leaseIntReqOwnP at Hc
            icases Hc with ⟨%sc, %ph, %qv, Hq, %Hqv, #Hopt, -⟩
            cases hreq : c.ttlReq with
            | none =>
              -- (lease 7(b)) unreachable: the body is the request's (`EOF` at the whole body), which `a`'s protocol
              -- gives a time-to-live request (`leaseProtoOk`'s request clause, `□ req`), and decoding gives it back
              -- the bytes read are the body (`EOF` from the body's reader, through `MaxBytesReader`)
              ihave ⟨-, %Hwhole⟩ := HEof $$ %(interface.mkOk (go.GoType.PointerType errors.errorString.ty) #xe) [] %rfl
              · unfold http.ioEOF; iexact Heof
              -- the request knowledge of `a`'s protocol: a time-to-live request in the body
              ihave %Hlr := (Hproto R Hpath).2.2.2.2.2.2.2 γk $$ Hrq
              exfalso
              have hys : ys = R.body := by simpa using Hwhole
              have hm : R.meth = go!"POST" := by assumption
              obtain ⟨c', hc', hu', hs'⟩ := Hlr ⟨hm, by assumption⟩
              obtain ⟨-, -, -, huniq⟩ := Hcw
              have hcc : c = c' :=
                huniq c' trivial ((EtcdPb.pbLeaseIntReqC_ufValid c').2 hu') (by rw [hys, hc']; rfl)
              rw [hcc] at hreq
              rw [hreq] at hs'
              exact absurd hs' (by decide)
            | some o =>
            iunfold EtcdPb.optTtlReq at Hopt
            iunfold EtcdPb.leaseTTLReqRoC at Hopt
            icases Hopt with ⟨%Hphn, #Hcells, -, -⟩
            iunfold EtcdPb.leaseTTLReqCells at Hcells
            iunfold EtcdPb.leaseTTLReqFields at Hcells
            icases Hcells with ⟨#HoID, #HoKeys⟩
            iStructNamed Hq
            obtain ⟨Hph, -, -⟩ := Hqv
            rw [Hph]
            -- `l := h.l.Lookup(id)`: a reader of the lessor at a lower bound `m`, its slot borrowed
            -- from the pool for the call (as `checkLeaseTimeToLive`)
            ihave #Plz : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
            · iPkgInit
            ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
            · iapply isPkgInit_access $$ Plz
            icases Hli with ⟨#HNF, -, -, -, -, -, -, -, -, -, #HNP⟩
            ihave #Hinv' := Hinv
            iunfold lease.lessorInv at Hinv'
            icases Hinv' with ⟨-, #Hpin, -, #HRI⟩
            iapply fupd_wp
            imod lease.lessorLb_get γl ⊤ (fun _ _ => CoPset.mem_full) $$ HRI with ⟨%m, #Hmlb⟩
            imod lease.lessorRdPool_borrow γl ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool Htok]
              with ⟨Hrdo, Hback⟩
            · iframe #; iframe
            imodintro
            wp_auto
            rw [Hl]
            wp_auto
            iunfold lease.lessorRdOf at Hrdo
            icases Hrdo with ⟨%lp', #Hpin', Hrd⟩
            ihave %Heq := lease.lessorPin_agree γl lp lp' $$ [$Hpin $Hpin']
            subst Heq
            try wp_auto
            wp_apply (hLk lp γl o.id m none none) $$ [$Hrd] as %l ⟨Hrd, Hlk, -⟩
            · iframe Hinv Hmlb
              rw [show lease.lookupViewW (GF := GF) γl none none = iprop(True) from rfl]; itrivial
            iapply fupd_wp
            imod Hback $$ [Hrd] with Htok
            · iunfold lease.lessorRdOf; iexists lp; iframe Hpin Hrd
            imodintro
            icases Hlk with (⟨%Hnull, -⟩ | ⟨#Hlo, #Hlive⟩)
            · -- no lease: `404`, `lease.ErrLeaseNotFound.Error()`
              subst Hnull
              iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at HNF
              icases HNF with ⟨%eNF, #HeNF, -, %mNF, #HmNF⟩
              wp_auto
              wp_apply HmNF
              wp_apply hError H _ a R γk _ (W64 404) $$ [$Hw Hhd] as Hw
              · isplitr
                · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
                isplitr
                · ipureintro; decide
                simp only [http.hdrsReady]
                iexists hs'; iframe; ipureintro; exact Hrdy
              try wp_auto
              wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
              iframe Htok
              unfold http.handlerDone; ileft; iexists _, _; iexact Hw
            ihave #Hlo' := Hlo
            iunfold lease.isLeaseObj at Hlo'
            icases Hlo' with ⟨%Hlnn, -⟩
            simp only [Hlnn, decide_false]
            wp_auto
            -- `&pb.ResponseHeader{}`, frozen at once
            imod leasehttp.emptyHdr_freeze _ ⊤ $$ «$v0» with #Hhdr
            -- `int64(l.Remaining().Seconds())`
            wp_apply hRem γl l $$ [Htok] as %dr Htok
            · iframe #; iframe Htok; ipureintro; exact Hb
            wp_apply hSec dr as %fs -
            try wp_auto
            wp_apply wp_float64_to_int64 as %x -
            try wp_auto
            -- `l.TTL()`: the lease's `ttl` field, read-only
            iapply fupd_wp
            imod leasehttp.leaseLiveFrom_ttlField γl m o.id l ⊤ (fun _ _ => CoPset.mem_full)
              $$ [$HRI $Hlive] with ⟨%t, #Ht⟩
            imodintro
            wp_apply hTTL l t _ $$ [Ht] as -
            · iframe #
            try wp_auto
            -- `if lreq.LeaseTimeToLiveRequest.Keys { ... resp.LeaseTimeToLiveResponse.Keys = kbs }`, joined
            wp_join iprop(∃ (v : go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse)
                (ss : List GoSlice) (kb : List (List w8)),
                «$v0_ptr» ↦ v ∗ EtcdPb.hdrRoC v.Header' ⟨0, 0, 0, 0, 0, []⟩ ∗ v.Keys' ↦*□ ss ∗
                EtcdPb.keysFz ss kb ∗
                ⌜v.ID' = o.id ∧ v.unknownFields' = slice.nil ∧ (o.keys = false → kb = [])⌝ ∗
                levelTok lease.leaseLvl ∗ l_ptr ↦ l ∗ resp_ptr ↦ «$r0_ptr» ∗
                ∃ rv : go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse,
                  «$r0_ptr» ↦ rv ∗
                  ⌜rv.LeaseTimeToLiveResponse' = «$v0_ptr» ∧ rv.unknownFields' = slice.nil⌝)
              at next with [«$v0» Htok l resp «$r0»]
              as ⟨%v1, %ss, %kb, «$v0», #Hhdr1, #Hks1, #Hkz1, %Hv1, Htok, l, resp, %rv, «$r0», %Hrv⟩
            · cases hk : o.keys
              · wp_auto
                wp_join_done
                iexists _, [], []
                iframe
                isplitr
                · iexact Hhdr
                isplitr
                · iapply ownSlice_nil
                isplitr
                · unfold EtcdPb.keysFz; iapply (BigSepL2.bigSepL2_nil).2; iempintro
                ipureintro; exact ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩
              · wp_auto
                -- `ks := l.Keys()`, as a reader at `m`
                wp_apply hKeys γl l o.id (.reader m) $$ [Htok] as %kss %ksl ⟨Hksl, Hpre, -, %Hnd⟩
                · rw [lease.keysPre_reader]; iframe #; iframe Htok; ipureintro; exact Hb
                rw [lease.keysPre_reader]
                icases Hpre with ⟨-, Htok, -⟩
                ihave %Hkl := ownSlice_len _ _ _ $$ Hksl
                try wp_auto
                -- `kbs := make([][]byte, len(ks))`
                wp_apply (wp_slice_make2 (V := GoSlice)
                  (st := go.GoType.SliceType (go.GoType.SliceType go.byte)) kss.len) as %kbsl ⟨Hkbs, -⟩
                · ipureintro; exact Hkl.2
                try wp_auto
                -- `for i := range ks { kbs[i] = []byte(ks[i]) }`, each slice frozen as it is made
                wp_apply (leasehttp.wp_slice_for_range_ro (V := GoString) _ kss ksl (DFrac.own 1) _
                  (fun j => iprop(∃ (pre : List GoSlice) (y : w64), i_ptr ↦ y ∗ ks_ptr ↦ kss ∗
                    kbs_ptr ↦ kbsl ∗ kbsl ↦* (pre ++ List.replicate (ksl.length - j) (zero_val GoSlice)) ∗
                    ⌜pre.length = j⌝ ∗ EtcdPb.keysFz pre (ksl.take j)))) $$ Hksl [i ks kbs Hkbs]
                · iexists [], _
                  iframe
                  isplitl
                  · rw [List.nil_append, Nat.sub_zero, Hkl.1]; iframe
                  isplitr
                  · ipureintro; rfl
                  unfold EtcdPb.keysFz; simp only [List.take_zero]
                  iapply (BigSepL2.bigSepL2_nil).2; iempintro
                · imodintro
                  iintro %j %y %hy ⟨%pre, %y0, i, ks, kbs, Hp, %Hpre, #Hkz⟩ Hksl
                  have hj : j < ksl.length := (List.getElem?_eq_some_iff.1 hy).1
                  try wp_auto
                  have hjl : (j : Int) < sint.Z kss.len := by have := Hkl.1; have := Hkl.2; word
                  have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
                  have hc : sint.Z (W64 (j : Int)) < sint.Z kss.len := by word
                  have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
                  simp only [h0, hc, _root_.and_self, ↓reduceIte]
                  wp_apply (wp_load_slice_index (t := go.string) kss (sint.Z (W64 (j : Int))) ksl
                    (DFrac.own 1) y h0) $$ [Hksl] as Hksl
                  · iframe; ipureintro; rw [hsj]; exact hy
                  wp_apply (wp_string_to_bytes y) as %bs ⟨Hbs, -⟩
                  imod ownSlice_persist _ _ _ $$ Hbs with #Hbs
                  try wp_auto
                  ihave %Hpl := ownSlice_len _ _ _ $$ Hp
                  have hjn : j + (ksl.length - j) = ksl.length := by omega
                  have hpl : ksl.length = sint.nat kbsl.len := by
                    rw [← Hpl.1, List.length_append, List.length_replicate, Hpre, hjn]
                  have hc' : sint.Z (W64 (j : Int)) < sint.Z kbsl.len := by
                    have := Hpl.2; have := hpl; word
                  simp only [h0, hc', _root_.and_self, ↓reduceIte]
                  wp_apply (wp_store_slice_index (t := go.GoType.SliceType go.byte) kbsl
                    (sint.Z (W64 (j : Int))) _ bs) $$ [Hp] as Hp
                  · iframe Hp; ipureintro; constructor
                    · exact h0
                    · rw [List.length_append, List.length_replicate, Hpre, hjn, hpl]; word
                  try wp_auto
                  have hk : ksl.length - j = (ksl.length - (j + 1)) + 1 := by omega
                  rw [hsj, hk, ← Hpre, leasehttp.set_mid, Hpre]
                  iframe Hksl
                  isplitr
                  · ipureintro; rfl
                  iexists pre ++ [bs], W64 (j : Int)
                  iframe
                  isplitr
                  · ipureintro; simp [Hpre]
                  rw [List.take_add_one, hy, Option.toList_some]
                  unfold EtcdPb.keysFz
                  iapply (BigSepL2.bigSepL2_snoc (PROP := IProp GF)).mpr
                  isplitl
                  · iexact Hkz
                  iexact Hbs
                · iintro ⟨%pre, %y0, i, ks, kbs, Hp, %Hpre, #Hkz⟩ Hksl
                  rw [Nat.sub_self, List.replicate_zero, List.append_nil, List.take_length]
                  imod ownSlice_persist _ _ _ $$ Hp with #Hp
                  try wp_auto
                  wp_join_done
                  iexists _, pre, ksl
                  iframe
                  isplitr
                  · iexact Hhdr
                  isplitr
                  · iexact Hp
                  isplitr
                  · iexact Hkz
                  isplitr
                  · ipureintro; exact ⟨rfl, rfl, fun h => by cases h⟩
                  ipureintro; exact ⟨rfl, rfl⟩
            -- `l.Demoted()`: `500`, `lease.ErrNotPrimary.Error()`
            wp_apply hDem γl l $$ [Htok] as %dem Htok
            · iframe #; iframe Htok; ipureintro; exact Hb
            wp_if_destruct
            · -- not demoted: `proto.Marshal(resp)`: the response frozen, level by level
              imod leasehttp.ttlResp_freezeK _ _ _ _ _ _ ⊤ rfl Hv1.2.1 $$ [$«$v0» $Hhdr1 $Hks1 $Hkz1]
                with #Hto
              imod leasehttp.intResp_freeze _ _ _ _ ⊤ Hrv.1 Hrv.2 $$ [$«$r0» $Hto] with #Hro'
              -- (T5(b), 2026-12-05) its unknown fields valid, which `leaseTTLBodyOk` states
              ihave %Hufv := EtcdPb.leaseIntRespRoC_valid _ _ $$ Hro'
              have hsz : EtcdPb.leaseIntRespSize
                  ⟨some ⟨some ⟨0, 0, 0, 0, 0, []⟩, v1.ID', v1.TTL', v1.GrantedTTL', kb, []⟩, []⟩ < 2 ^ 48 := by
                cases hk : o.keys
                · rw [Hv1.2.2 hk]; exact leasehttp.intResp_size _ _ _
                · -- `Keys: true`: the keys' records below `2^47`, so the response below `2^48`, which
                  -- `proto.Marshal` takes (#85). No proved fact bounds them: each key is below
                  -- `2^63 - 1` bytes (`itemKeysShort`) and nothing bounds how many a lease holds
                  -- below `2^48`'s share (#90, keys-size, 2026-12-09; `notes/STATUS.md`)
                  apply leasehttp.intResp_size_keys
                  sorry
              have hM := hMar EtcdPb.pbLeaseIntRespC hKIp «$r0_ptr» _ trivial hsz
              simp only [EtcdPb.pbLeaseIntRespC_ty, EtcdPb.pbLeaseIntRespC_roC] at hM
              wp_apply hM $$ [] as %d ⟨Hd, -, -⟩
              · iframe #
              try wp_auto
              -- `w.Header().Set("Content-Type", "application/protobuf")`, then `w.Write(v)`
              ihave #Phttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
              · iPkgInit
              wp_apply hRespHeader (GoInterface.ok wi) wi hs' rfl $$ [$Hhd] as %hm ⟨Hhm, Hhback⟩
              try wp_auto
              wp_apply hHeaderSet hm hs' _ _ $$ [$Hhm] as Hhm
              ihave Hhd := Hhback $$ Hhm
              try wp_auto
              wp_apply hWrite H _ wi a R γk none [] d _ _ rfl $$ [$Hw $Hd Hhd] as %n %werr ⟨%k, Hd, Hw, -, -⟩
              · isplitr
                · -- a `200` whose body is the encoded response, its time-to-live response and header set
                  imodintro; simp only [Option.getD_none, List.nil_append]; iapply (Hproto R Hpath).2.2.2.1
                  exact ⟨_, rfl, Hufv, _, _, rfl, rfl⟩
                simp only [http.hdrsReady]
                iexists _; iframe; ipureintro
                exact ⟨(Hproto R Hpath).2.2.2.2.2.1 _ _ Hrdy.1,
                  http.respHdrsOk_hdrSet _ _ _ Hrdy.2 (by decide) (by decide)⟩
              try wp_auto
              wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
              iframe Htok
              unfold http.handlerDone; ileft; iexists _, _; iexact Hw
            · -- demoted
              iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at HNP
              icases HNP with ⟨%eNP, #HeNP, -, %mNP, #HmNP⟩
              wp_auto
              wp_apply HmNP
              wp_apply hError H _ a R γk _ (W64 500) $$ [$Hw Hhd] as Hw
              · isplitr
                · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
                isplitr
                · ipureintro; decide
                simp only [http.hdrsReady]
                iexists hs'; iframe; ipureintro; exact Hrdy
              try wp_auto
              wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
              iframe Htok
              unfold http.handlerDone; ileft; iexists _, _; iexact Hw
          iapply BigAndL.bigAndL_cons.2
          isplit
          · simp only [chan.blockingClausePre]
            iexists _root_.Perennial.time.Time, inferInstance, inferInstance, inferInstance, inferInstance,
              tch, γa
            isplitr
            · ipureintro; rfl
            isplitr
            · iapply is_bag_is_chan $$ Htch
            iapply bag_recv_au $$ [$Hlc1 $Hlc2] Htch
            inext
            iintro %t -
            -- `http.Error(w, ErrLeaseHTTPTimeout.Error(), 408)`
            iunfold errorsNewVar at HErrT
            icases HErrT with ⟨⟨%xT, #HxT, #HET⟩, -⟩
            wp_auto
            wp_apply HET
            wp_apply hError H _ a R γk _ (W64 408) $$ [$Hw Hhd] as Hw
            · isplitr
              · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
              isplitr
              · ipureintro; decide
              simp only [http.hdrsReady]
              iexists hs'; iframe; ipureintro; exact Hrdy
            try wp_auto
            wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
            iframe Htok
            unfold http.handlerDone; ileft; iexists _, _; iexact Hw
          iapply BigAndL.bigAndL_nil.2
          itrivial
        · -- neither prefix: `400`, the message `unknown request path %q`
          ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
          · iPkgInit
          wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %sp ⟨Hsp, -⟩
          try wp_auto
          wp_apply _root_.Perennial.fmt.wp_Sprintf_pure _
            [.lit go!"unknown request path ", .dir none _root_.Perennial.fmt.verb_q] _ _
            [.str R.path] _ (by fmt_encode) (by fmt_fits) (.str _ _ _ .nil) $$ [$Hfmt $Hsp]
            as %msg -
          wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
          · isplitr
            · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
            isplitr
            · ipureintro; decide
            simp only [http.hdrsReady]
            iexists hs'; iframe; ipureintro; exact Hrdy
          try wp_auto
          wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
          iframe Htok
          unfold http.handlerDone; ileft; iexists _, _; iexact Hw
    · -- the read failed: `413` if a `*MaxBytesError` is in the error's tree, else `400`
      cases err with
      | nil => exact absurd rfl Herr.1
      | ok ei =>
      iunfold http.mbErrTree at HEe
      icases HEe with ⟨%Smb, %HSmb, #Htree⟩
      wp_auto
      wp_apply hAsType Smb (GoInterface.ok ei) (T' := Loc) $$ [] as %emb %found -
      · iframe #; ipureintro; exact HSmb
      wp_if_destruct
      · wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
        · isplitr
          · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
          isplitr
          · ipureintro; decide
          simp only [http.hdrsReady]
          iexists hs'; iframe; ipureintro; exact Hrdy
        -- the deferred `r.Body.Close()`
        wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
        iframe Htok
        unfold http.handlerDone; ileft; iexists _, _; iexact Hw
      · wp_apply hError H _ a R γk _ (W64 413) $$ [$Hw Hhd] as Hw
        · isplitr
          · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
          isplitr
          · ipureintro; decide
          simp only [http.hdrsReady]
          iexists hs'; iframe; ipureintro; exact Hrdy
        -- the deferred `r.Body.Close()`
        wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
        iframe Htok
        unfold http.handlerDone; ileft; iexists _, _; iexact Hw
  · -- not a `POST`: `405`
    wp_apply hError H _ a R γk _ (W64 405) $$ [$Hw Hhd] as Hw
    · isplitr
      · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
      isplitr
      · ipureintro; decide
      simp only [http.hdrsReady]
      iexists []; iframe; ipureintro; exact ⟨Hrh0, http.respHdrsOk_nil⟩
    iframe Htok
    unfold http.handlerDone; ileft; iexists _, _; iexact Hw

end proof

end EtcdGrove
end Perennial
