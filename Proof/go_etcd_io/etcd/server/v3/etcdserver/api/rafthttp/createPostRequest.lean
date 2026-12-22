/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/createPostRequest.lean` (rafthttp
stage 6e, 2026-10-24). Lean-first. The URL's path set and rendered (`URLString_spec`, a plain URL),
the request built (`NewRequest_spec`: it does not fail, so `lg.Panic` is not reached), five
headers set, the peer URLs' header last (`setPeerURLsHeader`, which keeps the others).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.createPostRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.setPeerURLsHeader
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String_ptr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

theorem rafthttp.createPostRequest.wp_proof
    (hURLString : http.URLString_spec (GF := GF))
    (hNewRequest : http.NewRequest_spec (GF := GF))
    (hSet : http.HeaderSetPtr_spec (GF := GF))
    (hIDStringPtr : types.ID.String_ptr.spec (GF := GF) (hG := hG))
    (hSetPeer : rafthttp.setPeerURLsHeader.spec (GF := GF) (hG := hG)) :
    rafthttp.createPostRequest.spec (GF := GF) (hG := hG) := by
  intro lg u path body K ct urls uvs fr cid Hlg Hu Hpath Hfit
  wp_start as ⟨Hbody, #Hurls⟩
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hhost⟩ := Hu
  wp_auto
  ihave #Hurlp : isPkgInit (PROP := IProp GF) pkg_id.net.url $$ []
  · iPkgInit
  wp_apply (hURLString uu_ptr (DFrac.own 1) { u with Path' := path } hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8
      hs9) $$ [uu] as uu
  · iframe #
    iexact uu
  (try wp_auto)
  wp_apply (hNewRequest go!"POST" _ body K u.Host' path (Or.inl rfl) hhost Hpath (Or.inl rfl)) $$ [Hbody]
    as %req ⟨Hreq, Hstr⟩
  · iexact Hbody
  (try wp_auto)
  -- the headers
  iunfold http.reqOwn at Hreq
  icases Hreq with ⟨%hm, #Hhf, Hhm, Hrest, %Hcan0⟩
  ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Hpver : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version $$ []
  · iPkgInit
  ihave #Hvi : iprop(globalAddr go_etcd_io.etcd.api.v3.version.Version ↦□ go!"3.8.0-alpha.0" ∗
      (∃ o6 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_6 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 6) o6) ∗
      globalAddr go_etcd_io.etcd.api.v3.version.MinClusterVersion ↦□ go!"3.0.0" ∗
      (∃ o7 o8 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_7 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 7) o7 ∗
        globalAddr go_etcd_io.etcd.api.v3.version.V3_8 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 8) o8) ∗
      (∃ o5 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_5 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 5) o5) ∗
        (∃ av : GoString, globalAddr go_etcd_io.etcd.api.v3.version.APIVersion ↦□ av)) $$ []
  · iapply isPkgInit_access $$ Hpver
  icases Hvi with ⟨#HVer, -, #HMCV, -⟩
  wp_apply (hSet _ hm _ _ _) $$ [Hhm] as Hhm
  · iframe; iframe #
  (try wp_auto)
  wp_apply (hIDStringPtr from_ptr (DFrac.own 1) fr) $$ [«from»] as %fs ⟨«from», %Hfs⟩
  · iframe; try iframe #
  (try wp_auto)
  wp_apply (hSet _ hm _ _ _) $$ [Hhm] as Hhm
  · iframe; iframe #
  (try wp_auto)
  wp_apply (hSet _ hm _ _ _) $$ [Hhm] as Hhm
  · iframe; iframe #
  (try wp_auto)
  wp_apply (hSet _ hm _ _ _) $$ [Hhm] as Hhm
  · iframe; iframe #
  (try wp_auto)
  wp_apply (hIDStringPtr cid_ptr (DFrac.own 1) cid) $$ [cid] as %cs ⟨cid, %Hcs⟩
  · iframe; try iframe #
  (try wp_auto)
  wp_apply (hSet _ hm _ _ _) $$ [Hhm] as Hhm
  · iframe; iframe #
  (try wp_auto)
  -- the peer URLs' header, the others kept
  ihave Hreq : http.reqOwn req ⟨go!"POST", u.Host', path, _, K.bytes⟩ $$ [Hhm Hrest]
  · iunfold http.reqOwn
    iexists hm
    iframe; iframe #
    isplitl [Hrest]
    · iunfold http.reqRest at Hrest
      iunfold http.reqRest
      iexact Hrest
    · ipureintro
      repeat' first | exact http.hdrsCanon_nil | refine http.hdrsCanon_hdrSet _ _ _ ?_ (by decide)
  wp_apply (hSetPeer req _ urls uvs Hfit) $$ [Hreq] as ⟨%hs, %Hhs, %Hpu, %Hidem, Hreq⟩
  · iframe; iframe #
  (try wp_auto)
  iapply HΦ
  iexists hs
  iframe Hreq Hstr
  isplitr
  · ipureintro
    refine ⟨?_, Hpu, ?_⟩
    rotate_left
    · apply Hidem
      simp only
      repeat (first
        | exact http.noIdemKey_nil
        | apply http.noIdemKey_hdrSet _ _ _ _ (by decide) (by decide))
    rw [Hhs _ (by decide)]
    simp only
    rw [http.hdrGet_hdrSet_ne _ _ _ _ (by decide), http.hdrGet_hdrSet_ne _ _ _ _ (by decide),
      http.hdrGet_hdrSet_ne _ _ _ _ (by decide), http.hdrGet_hdrSet_eq]
    exact Hfs
  · -- (renewhttp-fix, 2026-12-03) `X-Etcd-Cluster-ID`, the last `Set`
    ipureintro
    rw [Hhs _ (by decide)]
    simp only
    rw [http.hdrGet_hdrSet_eq]
    exact Hcs

end proof

end EtcdGrove
end Perennial
