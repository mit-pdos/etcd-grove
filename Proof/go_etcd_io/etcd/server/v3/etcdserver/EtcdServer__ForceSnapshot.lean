/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__ForceSnapshot.lean`. Lean-first
(no Rocq counterpart); D14i (2026-10-17).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ForceSnapshot
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Backend
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__ForceCommit
public import Proof.ReceiptTactics

@[expose] public section

set_option linter.unusedSectionVars false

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

theorem EtcdServer.ForceSnapshot.wp_proof
    (hBk : EtcdServer.Backend.spec (GF := GF) (hG := hG))
    (hFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG)) :
    EtcdServer.ForceSnapshot.spec (GF := GF) (hG := hG) := by
  intro s γbe
  wp_start as HFS
  iunfold srvFSA at HFS
  icases HFS with ⟨HFS, HFp⟩
  iunfold srvFS at HFS
  icases HFS with ⟨%f, HFS⟩
  iunfold srvFSR at HFS
  icases HFS with ⟨%γ, Hrd⟩
  iunfold srvFSP at HFp
  icases HFp with ⟨%d, Hbe, Hg, #Hro, Hop, #Hsup⟩
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  -- `s.Backend()`'s resolution: a time receipt, for a write-back token of `d` (`srvWbSup`)
  wp_take_receipt as Hr
  iunfold srvWbSup at Hsup
  imod Hsup $$ Hr with Hwb
  ihave Hbe' : srvBeAt (GF := GF) s (some (DFrac.own (1 : Qp).half.half, srvBeIface d.be)) $$ [Hbe]
  · simp only [srvBeAt]; iexact Hbe
  wp_apply hBk s γ (some (DFrac.own (1 : Qp).half.half, srvBeIface d.be)) $$ [Hrd Hbe']
    as %b ⟨Hrd, Hbe', %d', %Hb', -, %Hbv⟩
  · iframe #; iframe Hrd Hbe'
  have hb : b = srvBeIface d.be := Hbv _ _ rfl
  subst hb
  iunfold srvBeRO at Hro
  icases Hro with ⟨%gx, %Pk, #HB⟩
  ihave #Hcr := backend.commitReq_true (GF := GF) d.γB d.P Pk d.be
  wp_auto
  wp_apply (hFC d.γB d.P (mvcc.api.mvccW gx) Pk d.be backend.rdOpen iprop(True) iprop(True))
    $$ [$Hbpkg $HB $Hop $Hwb $Hcr] as ⟨Hop, -⟩
  iapply HΦ
  iunfold srvFSA
  isplitl [Hrd]
  · iunfold srvFS; iexists f; iunfold srvFSR; iexists γ; iexact Hrd
  irevert Hbe'
  simp only [srvBeAt]
  iintro Hbe'
  iunfold srvFSP
  iexists d
  iframe Hbe' Hg Hop
  isplitr
  · iunfold srvBeRO; iexists gx, Pk; iexact HB
  iunfold srvWbSup
  iexact Hsup

end proof

end EtcdGrove
end Perennial
