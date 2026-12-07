/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__leaseTimeToLiveAsPrimary.lean` (lease timing
S5 stage B, #90, 2026-12-06; the first slice, safety): `waitAppliedIndex`, the own claim's `Load`, the
lessor's `Lookup` (a reader of the lessor, its slot borrowed from the pool), on a miss a fresh read and a
second `Lookup`; the response `&pb.LeaseTimeToLiveResponse{Header: &pb.ResponseHeader{}, ID, TTL,
GrantedTTL}` (`Remaining().Seconds()`, the read-only `ttl`: `leaseLiveFrom_ttlPts`), its keys' conversion
(`leasePrimary_for_range_ro`), then `Demoted() || claim == 0` and the window's wait, `ErrLeaderChanged` on
either. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseTimeToLiveAsPrimary
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__waitAppliedIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseFreshRead
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__waitLeaseAckWindow
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Lookup
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__Remaining
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__TTL
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__Keys
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__Demoted
public import Spec.time.Duration__Seconds
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOpsB

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option hygiene false in
/-- The request's points-to, joined back from its fields. -/
local macro "ttl_req_back" : tactic => `(tactic| (
  ihave Hrq : r ↦{dq} v $$ [state ID Keys unknownFields sizeCache]
  · iapply typedPointsto_combine _ _ _ Hrn
    simp only [TypedPointsto.typedPointstoDef]
    (try simp only [hKeys])
    iframe))

set_option hygiene false in
/-- `return nil, errs.ErrLeaderChanged`. -/
local macro "ttl_ret_lc" : tactic => `(tactic| (
  (try wp_auto)
  ttl_req_back
  iapply HΦ
  iframe Hctx Hrrd Htok Hrq
  iright
  iframe HLCe
  ipureintro; exact ⟨rfl, by intro h; cases h⟩))

set_option hygiene false in
/-- `l := s.lessor.Lookup(lease.LeaseID(r.ID))`: a reader of the lessor at a lower bound `m`, its slot
borrowed from the pool for the call, given back after it. -/
local macro "ttl_borrow" : tactic => `(tactic| (
  iapply fupd_wp
  imod lease.lessorLb_get γl ⊤ (fun _ _ => CoPset.mem_full) $$ Hrdi with ⟨%m, #Hmlb⟩
  imod lease.lessorRdPool_borrow γl ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool Htok]
    with ⟨Hrdo, Hback⟩
  · iframe #; iframe
  imodintro))

set_option hygiene false in
/-- After `ttl_borrow` and steps that strip its later: the lookup, the slot given back. -/
local macro "ttl_lookup" : tactic => `(tactic| (
  (try wp_auto)
  iunfold lease.lessorRdOf at Hrdo
  icases Hrdo with ⟨%lp', #Hpin', Hrd⟩
  ihave %Heq := lease.lessorPin_agree γl lp lp' $$ [Hpin Hpin']
  · iframe #
  subst Heq
  (try wp_auto)
  wp_apply (hLk lp γl v.ID' m none none) $$ [Hrd] as %le ⟨Hrd, Hl, -⟩
  · iframe Hinv Hmlb Hrd
    rw [show lease.lookupViewW (GF := GF) γl none none = iprop(True) from rfl]; itrivial
  iapply fupd_wp
  imod Hback $$ [Hrd] with Htok
  · iunfold lease.lessorRdOf; iexists lp; iframe Hpin Hrd
  imodintro))

set_option hygiene false in
/-- After the response is built (`Hres : ttlRespOk resp v.ID'`): `if le.Demoted() || claim == 0`,
`if s.waitLeaseAckWindow(ctx, claim) != nil`, both `ErrLeaderChanged`; `return resp, nil`. -/
local macro "ttl_tail" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply (hDem γl le) $$ [Htok] as %dem Htok
  · iframe #; iframe Htok; ipureintro; exact Hbound
  cases dem with
  | true => ttl_ret_lc
  | false =>
    (try wp_auto)
    wp_if_destruct
    · ttl_ret_lc
    (try wp_auto)
    wp_apply (hW s E γr et tm w ctx cd claim) $$ [Hctx] as %werr Hctx
    · iframe #; iframe Hctx
    rcases werr with wei | _
    · ttl_ret_lc
    (try wp_auto)
    ttl_req_back
    iapply HΦ
    iframe Hctx Hrrd Htok Hrq
    ileft
    isplitr
    · ipureintro; rfl
    iunfold ttlRespOk at Hres
    iexact Hres))

set_option hygiene false in
/-- The found lease `le` (`Hlo`, `Hlive` at `m`): the response, its keys, then `ttl_tail`. -/
local macro "ttl_found" : tactic => `(tactic| (
  ihave #Hlo' := Hlo
  iunfold lease.isLeaseObj at Hlo'
  icases Hlo' with ⟨%Hnn, -, -, -⟩
  simp only [Hnn, decide_false]
  (try wp_auto)
  -- `int64(le.Remaining().Seconds())`
  wp_apply (hRem γl le none none) $$ [Htok] as %dr ⟨Htok, -, -⟩
  · iframe #; iframe Htok
    isplitr
    · ipureintro; exact Hbound
    simp only [lease.expiryFrag, lease.leaseAnchor]
    isplitl <;> itrivial
  wp_apply (hSec dr) as %fs -
  (try wp_auto)
  wp_apply wp_ArbitraryInt as %x -
  (try wp_auto)
  -- `le.TTL()`: the lease's `ttl` field, read-only
  iapply fupd_wp
  imod leaseLiveFrom_ttlPts γl m v.ID' le ⊤ (fun _ _ => CoPset.mem_full) $$ [Hrdi Hlive]
    with ⟨%t, #Ht⟩
  · iframe #
  imodintro
  wp_apply (hTTL le t _) $$ [Ht] as -
  · iframe #
  (try wp_auto)
  ihave ⟨«$v0», %Hhn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$v0»
  cases hKeys : v.Keys' with
  | false =>
    (try wp_auto)
    ihave Hres : ttlRespOk «$r0_ptr» v.ID' $$ [«$r0» «$v0»]
    · iunfold ttlRespOk
      iexists _
      iframe «$r0»
      simp only
      isplitr
      · ipureintro; exact Hhn
      isplitr
      · ipureintro; first | rfl | trivial
      isplitl [«$v0»]
      · iexists _; iframe «$v0»; iexists []; isplitl
        · iapply ownSlice_nil
        · ipureintro; exact ufWire_nil _
      isplitr
      · iexists []; isplitl
        · iapply ownSlice_nil
        · ipureintro; exact ufWire_nil _
      iexists []
      isplitl
      · iapply ownSlice_nil
      iapply BigSepL.bigSepL_nil.2; itrivial
    ttl_tail
  | true =>
    (try wp_auto)
    -- `ks := le.Keys()`, as a reader at `m`
    wp_apply (hK γl le v.ID' (.reader m)) $$ [Htok] as %kss %ksl ⟨Hksl, Hpre, Hpost, %Hnd⟩
    · iframe Hlo; rw [lease.keysPre_reader]; iframe Htok Hlive; ipureintro; exact Hbound
    ihave Hpre : iprop(lease.leaseLiveFrom γl m v.ID' le ∗ levelTok lease.lessorLvl ∗
        ⌜threadBound GF ≤ 2 ^ 30 - 1⌝) $$ [Hpre]
    · rw [← lease.keysPre_reader]; iexact Hpre
    icases Hpre with ⟨-, Htok, -⟩
    ihave #Hkf : lease.leaseKeysFrom γl m v.ID' le ksl $$ [Hpost]
    · rw [← lease.keysPost_reader]; iexact Hpost
    ihave %Hshort := lease.leaseKeysFrom_short γl m v.ID' le ksl $$ Hkf
    ihave %Hkl := ownSlice_len _ _ _ $$ Hksl
    (try wp_auto)
    -- `kbs := make([][]byte, len(ks))`
    wp_apply (wp_slice_make2 (V := GoSlice)
      (st := go.GoType.SliceType (go.GoType.SliceType go.byte)) kss.len) as %kbsl ⟨Hkbs, -⟩
    · ipureintro; exact Hkl.2
    (try wp_auto)
    -- `for i := range ks { kbs[i] = []byte(ks[i]) }`
    wp_apply (leasePrimary_for_range_ro (V := GoString) _ kss ksl (DFrac.own 1) _
      (fun j => iprop(∃ (pre : List GoSlice) (y : w64), i_ptr ↦ y ∗ ks_ptr ↦ kss ∗
        kbs_ptr ↦ kbsl ∗ kbsl ↦* (pre ++ List.replicate (ksl.length - j) (zero_val GoSlice)) ∗
        ⌜pre.length = j⌝ ∗
        [∗list] kb ∈ pre, ∃ k : List w8, kb ↦* k ∗ ⌜sint.Z kb.len < 2 ^ 63 - 1⌝)))
        $$ Hksl [i ks kbs Hkbs]
    · iexists [], _
      iframe
      isplitl
      · rw [List.nil_append, Nat.sub_zero, Hkl.1]; iframe
      isplitr
      · ipureintro; rfl
      iapply BigSepL.bigSepL_nil.2; itrivial
    · imodintro
      iintro %j %y %hy ⟨%pre, %y0, i, ks, kbs, Hp, %Hpre, Hkbl⟩ Hksl
      have hj : j < ksl.length := (List.getElem?_eq_some_iff.1 hy).1
      (try wp_auto)
      have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
      have hc : sint.Z (W64 (j : Int)) < sint.Z kss.len := by
        have := Hkl.1; have := Hkl.2; unfold sint.nat at this; word
      have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      wp_apply (wp_load_slice_index (t := go.string) kss (sint.Z (W64 (j : Int))) ksl
        (DFrac.own 1) y h0) $$ [Hksl] as Hksl
      · iframe; ipureintro; rw [hsj]; exact hy
      wp_apply (wp_string_to_bytes y) as %bs ⟨Hbs, -⟩
      ihave %Hbl := ownSlice_len _ _ _ $$ Hbs
      (try wp_auto)
      ihave %Hpl := ownSlice_len _ _ _ $$ Hp
      have hjn : j + (ksl.length - j) = ksl.length := by omega
      have hpl : ksl.length = sint.nat kbsl.len := by
        rw [← Hpl.1, List.length_append, List.length_replicate, Hpre, hjn]
      have hc' : sint.Z (W64 (j : Int)) < sint.Z kbsl.len := by
        have := Hpl.2; have := hpl; unfold sint.nat at this; word
      simp only [h0, hc', _root_.and_self, ↓reduceIte]
      wp_apply (wp_store_slice_index (t := go.GoType.SliceType go.byte) kbsl
        (sint.Z (W64 (j : Int))) _ bs) $$ [Hp] as Hp
      · iframe Hp; ipureintro; constructor
        · exact h0
        · rw [List.length_append, List.length_replicate, Hpre, hjn, hpl]; unfold sint.nat; word
      (try wp_auto)
      have hk : ksl.length - j = (ksl.length - (j + 1)) + 1 := by omega
      rw [hsj, hk, ← Hpre, leasePrimary_set_mid, Hpre]
      iframe Hksl
      isplitr
      · ipureintro; rfl
      iexists pre ++ [bs], W64 (j : Int)
      iframe
      isplitr
      · ipureintro; simp [Hpre]
      -- (`iframe` has split `pre ++ [bs]` and framed `Hkbl` and `Hbs`)
      isplitr
      · ipureintro
        have h1 := Hshort y (List.mem_of_getElem? hy)
        rw [Hbl.1] at h1
        have h3 := Hbl.2
        unfold sint.nat at h1
        word
      iapply BigSepL.bigSepL_nil.2; itrivial
    · iintro ⟨%pre, %y0, i, ks, kbs, Hp, %Hpre, Hkbl⟩ Hksl
      rw [Nat.sub_self, List.replicate_zero, List.append_nil]
      (try wp_auto)
      ihave Hres : ttlRespOk «$r0_ptr» v.ID' $$ [«$r0» «$v0» Hp Hkbl]
      · iunfold ttlRespOk
        iexists _
        iframe «$r0»
        simp only
        isplitr
        · ipureintro; exact Hhn
        isplitr
        · ipureintro; first | rfl | trivial
        isplitl [«$v0»]
        · iexists _; iframe «$v0»; iexists []; isplitl
          · iapply ownSlice_nil
          · ipureintro; exact ufWire_nil _
        isplitr
        · iexists []; isplitl
          · iapply ownSlice_nil
          · ipureintro; exact ufWire_nil _
        iexists pre
        iframe
      ttl_tail))

attribute [-instance] pure_wp_slice_for_range in
set_option maxHeartbeats 3200000 in
theorem EtcdServer.leaseTimeToLiveAsPrimary.wp_proof [HasExt clockExt]
    (hWai : EtcdServer.waitAppliedIndex.spec (GF := GF) (hG := hG))
    (hF : EtcdServer.leaseFreshRead.spec (GF := GF) (hG := hG))
    (hW : EtcdServer.waitLeaseAckWindow.spec (GF := GF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (hRem : lease.Lease.Remaining.spec (GF := GF) (hG := hG))
    (hSec : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (hK : lease.Lease.Keys.spec (GF := GF) (hG := hG))
    (hDem : lease.Lease.Demoted.spec (GF := GF) (hG := hG)) :
    EtcdServer.leaseTimeToLiveAsPrimary.spec (GF := GF) (hG := hG) := by
  intro s E ρ γr γl et tm w ctx cd r dq v
  wp_start as ⟨#Hreq, #Hr, #Het, #Htm, #Hlr, #HpoolB, Htok, Hctx, Hrrd, Hrq⟩
  icases lease.lessorRdPoolB_elim γl $$ HpoolB with ⟨#Hpool, %Hbound⟩
  ihave ⟨#Hci, -⟩ := isServerReadM_leasePrimary E.authOn s E γr $$ Hr
  ihave #Hlp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave #Prd : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.read $$ []
  · iPkgInit
  ihave #Ptm : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave ⟨-, ⟨%eNF, #HNF, #HNFe, -⟩⟩ := leaseErrsB $$ Hlp
  ihave ⟨%eLC, #HLC, #HLCe⟩ := leaderChangedErr $$ Prd
  ihave #Hlr' := Hlr
  iunfold srvLessorRd at Hlr'
  icases Hlr' with ⟨%lp, #Hlf, #Hinv⟩
  ihave #Hinv' := Hinv
  iunfold lease.lessorInv at Hinv'
  icases Hinv' with ⟨-, #Hpin, -, #Hrdi⟩
  ihave ⟨Hrq, %Hrn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hrq
  iStructNamed Hrq
  (try wp_auto)
  -- `if err := s.waitAppliedIndex(); err != nil { return nil, err }`
  wp_apply (hWai s E ρ γr) as %werr Hw
  · iframe #
  rcases werr with wei | _
  · icases Hw with (%Hwn | ⟨%Hwn, #Hwe⟩)
    · cases Hwn
    (try wp_auto)
    ttl_req_back
    iapply HΦ
    iframe Hctx Hrrd Htok Hrq
    iright
    iframe Hwe
    ipureintro; exact ⟨rfl, Hwn⟩
  iclear Hw
  -- the lessor's reader slot, borrowed before the steps that strip its later
  ttl_borrow
  (try wp_auto)
  -- `claim := s.leaseClaimMine.Load()`
  wp_apply (srvClaimMine_wp_load s E.γcl) $$ [] as %claim -
  · iframe #
  (try wp_auto)
  ttl_lookup
  icases Hl with (⟨%Hnull, -⟩ | ⟨#Hlo, #Hlive⟩)
  · -- `if le == nil`: a fresh read, then the lookup again
    subst Hnull
    (try wp_auto)
    wp_apply (hF s E γr et tm w ctx cd) $$ [Hctx Hrrd] as %t0 %ferr ⟨Hctx, Hrrd, -⟩
    · iframe #; iframe Hctx Hrrd
    rcases ferr with fei | _
    · ttl_ret_lc
    ttl_borrow
    (try wp_auto)
    ttl_lookup
    icases Hl with (⟨%Hnull, -⟩ | ⟨#Hlo, #Hlive⟩)
    · -- `return nil, lease.ErrLeaseNotFound`
      subst Hnull
      (try wp_auto)
      ttl_req_back
      iapply HΦ
      iframe Hctx Hrrd Htok Hrq
      iright
      iframe HNFe
      ipureintro; exact ⟨rfl, by intro h; cases h⟩
    ttl_found
  ttl_found

end proof

end EtcdGrove
end Perennial
