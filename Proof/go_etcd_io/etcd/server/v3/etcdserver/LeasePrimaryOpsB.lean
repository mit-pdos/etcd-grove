/-
**Lemmas for the lease-primary RPC paths** (lease timing S5 stage B, #90, 2026-12-06; the first slice):
the lessor's error variables `leaseRenewAsPrimary`, `leaseTimeToLiveAsPrimary` and `revokeExpiredLease`
return (`leaseErrsB`), `lessor.Renew`'s error disjunction (`leaseRenewErr`) as an error the gRPC layer
takes (`leaseRenewErr_applyErrIs`), the read package's `ErrLeaderChanged` (`leaderChangedErr`), and the
`ttl` field of a lease a reader found (`leaseLiveFrom_ttlPts`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLeasePrimary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.TtlKeys

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`lessor.Renew`'s errors** (persistent): `nil`, the lessor's `ErrNotPrimary` or its
`ErrLeaseNotFound`. -/
def leaseRenewErr (err : GoInterface) : IProp GF :=
  iprop(⌜err = GoInterface.nil⌝ ∨
    (∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.lease.ErrNotPrimary ↦□ GoInterface.ok e ∗
      ⌜err = GoInterface.ok e⌝) ∨
    (∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□ GoInterface.ok e ∗
      ⌜err = GoInterface.ok e⌝))

instance leaseRenewErr_persistent (err : GoInterface) : Persistent (leaseRenewErr (GF := GF) err) := by
  unfold leaseRenewErr; infer_instance

/-- **`leaseTimeToLiveAsPrimary`'s response** at `p`, for the request's `id`, with the granted TTL `t`: the success disjunct of its
post, but the error. -/
def ttlRespOk (p : Loc) (id t : w64) : IProp GF :=
  iprop(∃ x : etcdserverpb.LeaseTimeToLiveResponse, p ↦ x ∗
    ⌜x.Header' ≠ null⌝ ∗ ⌜x.ID' = id ∧ x.GrantedTTL' = t⌝ ∗
    (∃ hv : etcdserverpb.ResponseHeader, x.Header' ↦ hv ∗ hv.unknownFields' ↦* ([] : List w8)) ∗
    x.unknownFields' ↦* ([] : List w8) ∗
    (∃ (kbs : List GoSlice) (kss : List (List w8)), x.Keys' ↦* kbs ∗
      ([∗list] kb;k ∈ kbs;kss, kb ↦* k) ∗ ⌜ttlKeysSmall kss⌝))

end defs

section loop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A range loop over a slice the loop only reads** (a copy of `leasehttp/TtlResp.lean`'s
`leasehttp.wp_slice_for_range_ro`, which this package does not import): the keys' conversion of
`leaseTimeToLiveAsPrimary`. -/
theorem leasePrimary_for_range_ro {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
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

/-- **A range loop over a slice the loop only reads, whose body may `return`** (`leasePrimary_for_range_ro`
with a body that may also return: `R` on a return, which the continuation's first conjunct takes; the keys'
guard of `leaseTimeToLiveAsPrimary`, the fork's `lease-fix4`). -/
theorem leasePrimary_for_range_ret {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    (t : go.GoType) [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac)
    (body : GoFunc) (P : Nat → IProp GF) (R : val → IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗ sl ↦*{dq} vs -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, (⌜bv = executeVal⌝ ∗ P (i + 1) ∗ sl ↦*{dq} vs) ∨ (∃ v, ⌜bv = returnVal v⌝ ∗ R v) }}) -∗
    ((∀ v, R v -∗ Φ (returnVal v)) ∧ (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal)) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P j ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ ((∀ v, R v -∗ Φ (returnVal v)) ∧ (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal)) ∗
      "%Hj" ∷ ⌜j ≤ vs.length⌝ : IProp GF) $$ [i HP Hs HΦ]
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
    iintro %bv Hbv
    icases Hbv with (⟨%hbv, HP, Hs⟩ | ⟨%v, %hbv, HR⟩)
    · subst hbv
      iapply wp_for_post_do
      wp_auto
      iframe
      iexists (j + 1)
      have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
      rw [hw]
      have hj1 : j + 1 ≤ vs.length := hj
      iframe
      ipureintro; exact hj1
    · subst hbv
      iapply wp_for_post_return
      icases HΦ with ⟨HΦ, -⟩
      iapply HΦ $$ HR
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    icases HΦ with ⟨-, HΦ⟩
    iapply HΦ $$ HP Hs

theorem leasePrimary_set_mid {α : Type} (pre : List α) (k : Nat) (z p : α) :
    (pre ++ List.replicate (k + 1) z).set pre.length p = (pre ++ [p]) ++ List.replicate k z := by
  rw [List.replicate_succ, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
  simp

end loop

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The lessor's error variables `ErrNotPrimary` and `ErrLeaseNotFound` (`leaseInit`): `errors.New`
errors, which the gRPC layer takes (`applyErrIs`). -/
theorem leaseErrsB [_root_.Perennial.errors.Assumptions] :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ⊢
      (∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.lease.ErrNotPrimary ↦□
        GoInterface.ok e ∗ applyErrIs (GoInterface.ok e) ∗ ⌜errLeaf e⌝) ∗
      (∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□
        GoInterface.ok e ∗ applyErrIs (GoInterface.ok e) ∗ ⌜errLeaf e⌝) := by
  iintro #Hpkg
  ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hli with ⟨#Hnf, -, -, -, -, -, -, -, -, -, #Hnp, -⟩
  iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at Hnf Hnp
  icases Hnp with ⟨%e1, #He1, %Hl1, #Hm1⟩
  icases Hnf with ⟨%e2, #He2, %Hl2, #Hm2⟩
  isplitl
  · iexists e1; iframe He1; isplitl
    · iapply applyErrIs_leaf e1 Hl1; iunfold errMsgOk; iexact Hm1
    · ipureintro; exact Hl1
  · iexists e2; iframe He2; isplitl
    · iapply applyErrIs_leaf e2 Hl2; iunfold errMsgOk; iexact Hm2
    · ipureintro; exact Hl2

/-- **`Renew`'s error is one the gRPC layer takes.** -/
theorem leaseRenewErr_applyErrIs [_root_.Perennial.errors.Assumptions] (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ⊢
      leaseRenewErr err -∗ applyErrIs err := by
  iintro #Hpkg #He
  ihave ⟨⟨%eNP, #HNP, #HNPe, -⟩, ⟨%eNF, #HNF, #HNFe, -⟩⟩ := leaseErrsB $$ Hpkg
  iunfold leaseRenewErr at He
  icases He with (%Hn | ⟨%e, #He, %Hre⟩ | ⟨%e, #He, %Hre⟩)
  · subst Hn; iapply applyErrIs_nil
  · subst Hre
    ihave %Hee := typedPointsto_agree_wand _ _ _ _ _ $$ He HNP
    injection Hee with Hee; subst e; iexact HNPe
  · subst Hre
    ihave %Hee := typedPointsto_agree_wand _ _ _ _ _ $$ He HNF
    injection Hee with Hee; subst e; iexact HNFe

/-- The read package's `ErrLeaderChanged` (`readInit`): an `errors.New` error. -/
theorem leaderChangedErr [_root_.Perennial.errors.Assumptions] :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.read ⊢
      ∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrLeaderChanged ↦□
        GoInterface.ok e ∗ applyErrIs (GoInterface.ok e) := by
  iintro #Prd
  ihave Hri : (go_etcd_io.etcd.server.v3.etcdserver.read.readInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Prd
  icases Hri with ⟨-, -, -, -, #HLC, -, -, -, -⟩
  iapply errVarLeaf_get $$ HLC

/-- **The `ttl` field of a lease a reader found** is read-only (the history's `ttlTie`). -/
theorem leaseLiveFrom_ttlPts (γl : GName) (m : Nat) (id : w64) (l : Loc) (E : CoPset)
    (hE : ↑lease.lessorRdN ⊆ E) :
    lease.lessorRdInv (GF := GF) γl ∗ lease.leaseLiveFrom γl m id l ⊢
      |={E}=> ∃ t : w64, lease.lsF go!"ttl" l ↦□ t := by
  unfold lease.lessorRdInv lease.leaseLiveFrom lease.lessorAt
  iintro ⟨⟨%γr, #Hp, #Hinv, -⟩, #⟨%i, %σ, %Hi, %γr2, #Hp2, #Hidx⟩⟩
  ihave %H2 := lease.lessorPinR_agree γl γr γr2 $$ [$Hp $Hp2]
  subst H2
  iinv Hinv with Hb Hclose
  iunfold lease.lessorRdBody at Hb
  icases Hb with ⟨%hs, %Sm, >Ha, >HS, >%Hok, >%Hmono, HU, #Htie, Hids⟩
  ihave %Hhs := mono_list_auth_idx_lookup γr.1 _ hs i σ $$ Ha Hidx
  ihave HtieH := lease.ttlTies_heap γl hs $$ Htie
  icases HtieH with #>HtieH
  ihave #Hσ := BigSepL.bigSepL_lookup (Φ := fun _ σ => lease.ttlTieH (GF := GF) σ) Hhs $$ HtieH
  iunfold lease.ttlTieH at Hσ
  icases Hσ with ⟨-, #Hm⟩
  ihave ⟨%t', %Ht', #Ht2⟩ := BigSepM.bigSepM_lookup (Φ := fun i x => (iprop(∃ t' : w64,
    ⌜σ.2.2.lookup i = some t'⌝ ∗ lease.lsF go!"ttl" x ↦□ t') : IProp GF))
    (show Iris.Std.PartialMap.get? σ.1 id = some l from Hi.2) $$ Hm
  imod Hclose $$ [Ha HS HU Hids] with -
  · inext; iunfold lease.lessorRdBody; iexists hs, Sm; iframe Ha HS HU Htie Hids; ipureintro
    exact ⟨Hok, Hmono⟩
  imodintro
  iexists t'
  iexact Ht2

end proof

end EtcdGrove
end Perennial
