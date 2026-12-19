/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__getPeerHashKVs.lean` (#99, helper "http",
sub-helper http-gph, 2026-12-19). Lean-first (no Rocq counterpart). Not linked: it takes `HashByRev.spec`, whose
proof takes laws pending E.

`Members()` (`specU`: fresh clones whose peer URLs are `U`'s), the peers (each clone's `PeerURLs` slice persisted:
the entries share it), the client literal (as `leasehttp.RenewHTTP`'s proof builds it), and for each peer with URLs
`HashByRev` under `context.WithTimeout(context.Background(), …)`: `v3rpc.wp_WithTimeout_weak`'s `bg = true` arm,
whose child gives `HashByRev` its context facts (`ctxDoneErr_of_child`; `netCtxOk` through the child's `Context`
field, `Background()`'s chain answering `nil`; `ctxCauseOk` of its post).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__getPeerHashKVs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__MembersU
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__ID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.String
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WithTimeoutWeak

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section loop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A range loop over a slice the loop only reads, whose body may `continue` or `break`**
(`getRemotePeerURLs.lean`'s `wp_slice_for_range_roc`, with a body that may also break, ending the loop in `Q`). -/
private theorem wp_slice_for_range_brk {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (t : go.GoType)
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac) (body : GoFunc)
    (P : Nat → IProp GF) (Q : IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, (⌜bv = executeVal ∨ bv = continueVal⌝ ∗ P (i + 1)) ∨ (⌜bv = breakVal⌝ ∗ Q) }}) -∗
    ((P vs.length ∨ Q) -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P j ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ ((P vs.length ∨ Q) -∗ Φ executeVal) ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ :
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
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP)
    iintro %bv Hbv
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    have hj1 : j + 1 ≤ vs.length := hj
    icases Hbv with (⟨%hbv, HP⟩ | ⟨%hbv, HQ⟩)
    · rcases hbv with hbv | hbv <;> subst hbv
      · iapply wp_for_post_do
        wp_auto
        iframe
        iexists (j + 1)
        rw [hw]
        iframe
        ipureintro; exact hj1
      · iapply wp_for_post_continue
        wp_auto
        iframe
        iexists (j + 1)
        rw [hw]
        iframe
        ipureintro; exact hj1
    · subst hbv
      iapply wp_for_post_break
      iapply HΦ
      iright; iexact HQ
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    iapply HΦ
    ileft; iexact HP

end loop

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A peer `getPeerHashKVs` asks** (persistent): another member than `me`, its URLs (the `eps` slice, read-only)
some member's of the URL map `U`. -/
def gphPeerOk (U : w64 → Option (List GoString)) (me : w64) (p : peerInfo) : IProp GF :=
  iprop(∃ us : List GoString, p.eps' ↦*□ us ∗ ⌜(∃ k, U k = some us) ∧ p.id' ≠ me⌝)

instance gphPeerOk_persistent (U : w64 → Option (List GoString)) (me : w64) (p : peerInfo) :
    Persistent (gphPeerOk (GF := GF) U me p) := by
  unfold gphPeerOk; infer_instance

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

attribute [-instance] pure_wp_slice_for_range in
theorem EtcdServer.getPeerHashKVs.wp_proof
    (hMembers : membership.RaftCluster.Members.specU (GF := GF) (hG := hG))
    (hMemberID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hLogger : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hID : membership.RaftCluster.ID.spec (GF := GF) (hG := hG))
    (hIDString : types.ID.String.spec (GF := GF) (hG := hG))
    (hReqT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hHBR : HashByRev.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hZString : zap.String.spec (GF := GF) (hG := hG))
    (hZInt64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hZError : zap.Error.spec (GF := GF) (hG := hG)) :
    EtcdServer.getPeerHashKVs.spec (GF := GF) (hG := hG) := by
  intro s cl lg U cid me et tm rt Hk rev
  wp_start as ⟨#Hcci, #Hclf, #Hrc, #Hcid, #Hme, #Hlgf, #Hlgok, Hrd, #Hrtf, #Hrt, #Het, #Htm, #Hpeers⟩
  ihave #Pmem : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hrcg := (membership.isRaftClusterU_static cl U).1 $$ Hrc
  wp_auto
  wp_apply (hMembers cl _ U) $$ [] as %msl ⟨%l, Hmsl, Hms, %Hvals⟩
  · iframe #
  ihave %Hmlen := ownSlice_len _ _ _ $$ Hmsl
  wp_apply (wp_slice_make3 (V := peerInfo) (W64 0) msl.len ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; exact Hmlen.2⟩)
    as %psl0 ⟨Hpsl0, Hpcap0, -⟩
  ihave Hpcap0 := ownSliceCapZero_ownSliceCap _ $$ Hpcap0
  ipersist s
  wp_apply (wp_slice_for_range_brk _ msl (l.map Prod.fst) (DFrac.own 1) _
    (fun j => iprop(∃ (psl : GoSlice) (ps : List peerInfo) (x : Loc),
      peers_ptr ↦ psl ∗ psl ↦* ps ∗ ownSliceCap peerInfo psl (DFrac.own 1) ∗ m_ptr ↦ x ∗
      ([∗list] p ∈ l.drop j, membership.memberOwnV p.1 p.2) ∗ ([∗list] p ∈ ps, gphPeerOk U me p)))
    iprop(⌜False⌝)) $$ Hmsl [peers Hpsl0 Hpcap0 m Hms]
  · iexists psl0, [], _
    rw [List.drop_zero]
    iframe
    rw [BigSepL.bigSepL_nil.to_eq]
    itrivial
  · imodintro
    iintro %j %x %hx ⟨%psl, %ps, %x0, peers, Hps, Hpcap, m, Hms, #Hpok⟩
    rw [List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hp).1,
      (List.getElem?_eq_some_iff.mp hp).2]
    icases Hms with ⟨Hp, Hms⟩
    iunfold membership.memberOwnV at Hp
    icases Hp with ⟨%Hpnn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus⟩
    imod ownSlice_persist $$ Hpus with #Hpus
    wp_auto
    wp_apply (hMemberID s me) $$ []
    · iframe #
    by_cases hid : p.2.id = me
    · rw [decide_eq_true hid]
      wp_auto
      ileft
      isplitr
      · ipureintro; right; rfl
      iexists psl, ps, p.1
      iframe
      iexact Hpok
    · rw [decide_eq_false hid]
      wp_auto
      wp_apply (wp_slice_literal (V := peerInfo) [peerInfo.mk p.2.id pu])
      isplitr
      · ipureintro; rfl
      iintro %sl1 ⟨Hsl1, -⟩
      wp_apply (wp_slice_append (V := peerInfo) psl ps _ [peerInfo.mk p.2.id pu] (DFrac.own 1))
        $$ [$Hps $Hpcap $Hsl1] as %psl' ⟨Hps, Hpcap, -⟩
      ileft
      isplitr
      · ipureintro; left; rfl
      iexists psl', ps ++ [peerInfo.mk p.2.id pu], p.1
      iframe
      iapply BigSepL.bigSepL_snoc.2
      iframe #
      unfold gphPeerOk
      iexists p.2.peerURLs
      iframe #
      ipureintro
      exact ⟨Hvals p (List.mem_of_getElem? hp), hid⟩
  iintro (⟨%psl, %ps, %x, peers, Hps, Hpcap, m, -, #Hpok⟩ | %Hf)
  rotate_left
  · exact Hf.elim
  wp_auto
  sorry

end proof

end EtcdGrove
end Perennial
