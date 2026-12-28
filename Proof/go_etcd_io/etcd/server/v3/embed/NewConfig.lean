/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/NewConfig.lean`: the four `Parse` calls, the literal, `InitialClusterFromName`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.NewConfig
public import Spec.net.url.Parse
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__InitialClusterFromName
@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.peerURLOf_plain [GooseExts] {s : GoString} (h : types.plainPeerURL s) :
    http.urlRootPlain (netutil.peerURLOf s) := by
  have h1 := h.2
  have hne : s.drop 7 ≠ [] := by
    intro e; rw [e] at h1; revert h1; decide
  obtain ⟨h1a, h1b, hh, hp⟩ := h1
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, rfl, rfl, ?_, hne, ?_⟩
  all_goals first | (change ∀ c ∈ s.drop 7, _) | (simp [netutil.peerURLOf, _root_.Perennial.net.url.URLRec.val, stringToGoString]; done)
  generalize s.drop 7 = a at *
  have hi : a.idxOf (58 : w8) < a.length := by omega
  have hc : a[a.idxOf (58 : w8)] = (58 : w8) := List.getElem_idxOf hi
  intro c hcm
  rw [← List.take_append_drop (a.idxOf (58 : w8)) a, List.mem_append] at hcm
  rcases hcm with hcm | hcm
  · have := hh c hcm
    unfold http.urlHostByte at this; unfold http.hostByteNoEscape; omega
  · rw [List.drop_eq_getElem_cons hi, List.mem_cons] at hcm
    rcases hcm with rfl | hcm
    · rw [hc]; unfold http.hostByteNoEscape; right; right; right; right; right; decide
    · have := hp c hcm
      unfold http.hostByteNoEscape; omega

/-- A points-to at an equal value (the equation is checked by `rfl`, where `iexact` compares only up to reducible
unfolding). -/
theorem embed.ptsto_conv (l : Loc) (c c' : go_etcd_io.etcd.server.v3.embed.Config) :
    (l ↦ c : IProp GF) ⊢ ⌜c = c'⌝ -∗ l ↦ c' := by
  iintro H %h; rw [h]; iexact H

theorem embed.slice_conv {V : Type _} [ZeroVal V] [TypedPointsto (GF := GF) V] (s s' : GoSlice) (us : List V) :
    (s ↦* us : IProp GF) ⊢ ⌜s = s'⌝ -∗ s' ↦* us := by
  iintro H %h; rw [h]; iexact H

/-- `url.Parse` of a plain URL. -/
theorem embed.wp_parsePlain (hParse : _root_.Perennial.net.url.Parse.spec (GF := GF) (hG := hG)) (s : GoString)
    (hs : types.plainPeerURL s) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.net.url }}
      (App (Val (@! _root_.Perennial.net.url.Parse)) (Val #s))
    {{ (u : Loc), RET (PairV #u #interface.nil); u ↦ netutil.peerURLOf s }} := by
  iintro %Φ #Hpkg HΦ
  wp_apply (hParse _ (netutil.parseOk_plainPeer s hs)) as %u %err Hr
  rw [netutil.parseURL_plainPeer s hs]
  simp only [_root_.Perennial.net.url.userAt]
  icases Hr with ⟨%Herr, %ul, Hup, %Hul⟩
  subst Herr Hul
  iapply HΦ
  unfold netutil.peerURLOf
  iexact Hup

theorem embed.NewConfig.wp_proof
    (hParse : _root_.Perennial.net.url.Parse.spec (GF := GF) (hG := hG))
    (hGate : features.NewDefaultServerFeatureGate.spec (GF := GF) (hG := hG))
    (hInitial : embed.Config.InitialClusterFromName.spec (GF := GF) (hG := hG)) :
    embed.NewConfig.spec (GF := GF) (hG := hG) := by
  intro lvl
  wp_start as ⟨#Hv, #Hlvl⟩
  ihave ⟨#Hda, #Hdc⟩ := embed.varsInit_urls $$ Hv
  have h80 : types.plainPeerURL go!"http://localhost:2380" := by decide
  have h79 : types.plainPeerURL go!"http://localhost:2379" := by decide
  wp_auto
  wp_apply embed.wp_parsePlain hParse _ h80 as %u1 Hu1
  wp_apply embed.wp_parsePlain hParse _ h80 as %u2 Hu2
  wp_apply embed.wp_parsePlain hParse _ h79 as %u3 Hu3
  wp_apply embed.wp_parsePlain hParse _ h79 as %u4 Hu4
  have hpl := embed.peerURLOf_plain h80
  have hstr : embed.urlStr (netutil.peerURLOf go!"http://localhost:2380") = go!"http://localhost:2380" := rfl
  generalize netutil.peerURLOf go!"http://localhost:2380" = U80 at hpl hstr ⊢
  generalize netutil.peerURLOf go!"http://localhost:2379" = U79
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %l1 ⟨Hs1, -⟩
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %l2 ⟨Hs2, -⟩
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %l3 ⟨Hs3, -⟩
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %l4 ⟨Hs4, -⟩
  wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := Unit) go.string (go.GoType.StructType [])) as %m1 Hm1
  wp_apply (wp_mapInsert (K := GoString) (V := Unit) go.string) $$ Hm1 as Hm1
  wp_apply (wp_map_make1 (K := GoString) (V := Unit) go.string (go.GoType.StructType [])) as %m2 Hm2
  wp_apply (wp_mapInsert (K := GoString) (V := Unit) go.string) $$ Hm2 as Hm2
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %l5 ⟨Hs5, -⟩
  wp_auto
  wp_apply hGate _ _ $$ [] as %g ⟨%hg, Hgate⟩
  · iframe #
    ileft; ipureintro; rfl
  wp_apply (wp_map_make1 (K := GoString) (V := Bool) go.string go.bool) as %m3 Hm3
  let Z : GoSlice := slice.mk l5 (W64 (go.arrayLiteralSize [KeyedElement none (ElementExpression go.string
    go_etcd_io.etcd.server.v3.embed.DefaultLogOutput)])) (W64 (go.arrayLiteralSize [KeyedElement none
    (ElementExpression go.string go_etcd_io.etcd.server.v3.embed.DefaultLogOutput)]))
  let S (l : Loc) (U : _root_.Perennial.net.url.URL) : GoSlice := slice.mk l
    (W64 (go.arrayLiteralSize [KeyedElement none (ElementExpression _root_.Perennial.net.url.URL.ty #U)]))
    (W64 (go.arrayLiteralSize [KeyedElement none (ElementExpression _root_.Perennial.net.url.URL.ty #U)]))
  let r : embed.CfgRefs := ⟨S l1 U80, S l2 U79, S l3 U80, S l4 U79, Z, m1, m2, m3, «$v32_ptr», «$v4_ptr», «$v5_ptr», g⟩
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = { embed.defaultCfg r lvl with InitialCluster' := go!"" } := ⟨_, rfl⟩
  ihave Hc : («$r0_ptr» ↦ c1 : IProp GF) $$ [«$r0»]
  · rw [hc1]
    iapply embed.ptsto_conv $$ «$r0»
    ipureintro; rfl
  wp_apply hInitial _ (DFrac.own 1) (DFrac.own 1) c1 [U80] go!"default" (by simpa using hpl) $$ [Hc Hs3] as ⟨Hc, Hs3⟩
  · iframe Hc
    rw [hc1]
    iapply embed.slice_conv $$ Hs3
    ipureintro; rfl
  ihave Hc : («$r0_ptr» ↦ embed.defaultCfg r lvl : IProp GF) $$ [Hc]
  · rw [List.map_singleton, types.clusterStr_single, hstr, hc1]
    iapply embed.ptsto_conv $$ Hc
    ipureintro; rfl
  rw [show c1.AdvertisePeerUrls' = r.advertisePeer by rw [hc1]; rfl]
  iapply HΦ $$ %_ %r
  isplitl [Hc]
  · iexact Hc
  isplitl [Hs1]
  · iapply embed.slice_conv $$ Hs1
    ipureintro; rfl
  isplitl [Hs2]
  · iapply embed.slice_conv $$ Hs2
    ipureintro; rfl
  isplitl [Hs3]
  · iapply embed.slice_conv $$ Hs3
    ipureintro; rfl
  isplitl [Hs4]
  · iapply embed.slice_conv $$ Hs4
    ipureintro; rfl
  isplitl [Hs5]
  · iapply embed.slice_conv $$ Hs5
    ipureintro; rfl
  isplitl [Hm3]
  · iexact Hm3
  isplitl [«$v32»]
  · iexact «$v32»
  isplitr
  · ipureintro; exact hg
  isplitl [Hgate]
  · iexact Hgate
  unfold embed.ownDiscovery
  isplitl [«$v4»]
  · iexact «$v4»
  · iexact «$v5»

end proof

end EtcdGrove
end Perennial
