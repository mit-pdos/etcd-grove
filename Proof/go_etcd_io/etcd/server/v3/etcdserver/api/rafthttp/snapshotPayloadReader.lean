/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/snapshotPayloadReader.lean`
(pr-nocrash/etcd-22953). Lean-first. The trailer's declaration is read from the request's `Trailer`
map, lent by the body's reader between its reads (`http.bodyStream_trailer`); so is its value, at the
body's `EOF`, in the digest reader's `finish`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.snapshotPayloadReader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.newSnapshotDigestReader
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.SnapshotDigestLemmas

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

set_option maxHeartbeats 4000000 in
theorem rafthttp.snapshotPayloadReader.wp_proof
    (hNew : rafthttp.newSnapshotDigestReader.spec (GF := GF) (hG := hG))
    (hRead : rafthttp.snapshotDigestReader.Read.spec (GF := GF) (hG := hG))
    (hBodyRead : http.bodyStreamRead_spec (GF := GF)) :
    rafthttp.snapshotPayloadReader.spec (GF := GF) (hG := hG) := by
  intro r R rd Pre Φs e s0 Hs0
  wp_start as ⟨#Hreq, Hbs, #He⟩
  ihave #Hreq0 := Hreq
  iunfold http.reqAt at Hreq
  icases Hreq with ⟨-, -, -, -, #HB, %Hrdnn⟩
  ihave #Hhttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  ihave Hri : (go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.rafthttpInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, #HSD⟩
  iunfold EtcdGrove.errorsNewVar at HSD
  icases HSD with ⟨%xsd, #Hxsd, -⟩
  -- `_, declared := req.Trailer[snapshotDigestTrailer]`, the trailer lent by the body
  ihave ⟨⟨%tm, Htf, Htm⟩, Hback⟩ := http.bodyStream_trailer r R rd Pre Φs s0 $$ [$Hreq0 $Hbs]
  try wp_auto
  wp_apply http.wp_lookup2_trMap tm _ $$ [$Htm] as %sl %ok Htm
  ihave Hbs := Hback $$ [Htf Htm]
  · iexists tm; iframe
  try wp_auto
  ipersist req
  cases ok
  · -- not declared: the body itself
    try wp_auto
    iapply HΦ
    iexists (http.bodyStream rd Pre Φs)
    iframe Hbs
    iapply http.bodyStream_streamReaderOk hBodyRead rd Pre Φs e Hrdnn
  · -- declared: a digest reader over the body, checking the trailer at its `EOF`
    try wp_auto
    rw [recV_func]
    wp_apply (hNew rd _ (fun s => http.bodyStream rd Pre Φs s) iprop(True) Pre Φs e s0 Hs0) $$ [$Hbs]
      as %d Hd
    · iframe #
      isplitr
      · iapply http.bodyStream_strong hBodyRead rd Pre Φs e Hrdnn
      iunfold digestFinOk
      iintro !> %s1 %dg %Ψ ⟨Hbs, -⟩ HΨ
      rw [← recV_func]
      wp_auto
      ihave ⟨⟨%tm', Htf, Htm⟩, Hback⟩ := http.bodyStream_trailer r R rd Pre Φs s1 $$ [$Hreq0 $Hbs]
      wp_apply http.wp_HeaderValuesPtr_tr _ tm' _ $$ [$Htf $Htm] as %vsl ⟨Htf, Htm, %vs, #Hvs⟩
      ihave Hbs := Hback $$ [Htf Htm]
      · iexists tm'; iframe
      ihave %Hvl := ownSlice_len _ _ _ $$ Hvs
      try wp_auto
      wp_if_destruct
      · -- one value: compare it with the digest
        try wp_auto
        have hl1 : vs.length = 1 := by
          have h := Hvl.1; rw [Hif] at h; exact h
        cases vs with
        | nil => simp at hl1
        | cons v vs' =>
          rw [if_pos (by rw [Hif]; decide)]
          wp_apply wp_load_slice_index vsl (sint.Z (W64 0)) (v :: vs') DFrac.discard v (by decide) $$ [Hvs] as -
          · iframe Hvs; ipureintro; rfl
          try wp_auto
          wp_if_destruct
          · try wp_auto
            iapply HΨ; iframe
          · try wp_auto
            iapply HΨ; iframe
      · try wp_auto
        iapply HΨ; iframe
    try wp_auto
    iapply HΦ
    iexists (fun s => iprop(digestOwn d (fun s => http.bodyStream rd Pre Φs s) iprop(True) Pre Φs e s ∗ True))
    dsimp only
    iframe Hd
    iapply digest_streamReaderOk hRead $$ Hpkg

end proof

end EtcdGrove
end Perennial
