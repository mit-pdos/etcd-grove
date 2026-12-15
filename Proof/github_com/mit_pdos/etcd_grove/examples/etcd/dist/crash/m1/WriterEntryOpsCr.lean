/- I-L. (2026-12-14, #92 7709613090) **The membership operations at the combined writer link**: `EntryLinkOps` at
`crLink` pinned at `γr.raft.raft.boot.length`, at any share `qo` and raw-map predicate `WriterPr`, with the loan flag
set (the membership close consumes the live lock's last-write accessor). The four fields:
* `move`: `crMoveK`; `advance`: `crMoveK` read as an `lkStep` (as `lkStep_writer_advance` reads `lkMoveK_writer`);
* `skip`: `skip_done_crOpt`, the rejected change's unchanged models (`batchMeta_nonNormal`, `ilModel_rejected`), the
  boot prefix transported as in `writerEntryOpsBootOpt`;
* `close`: `writerEntryCr_closeBootOpt` at the accessor `hTM rfl`.
Defs tier. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EntryLinkOps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterBatchClose
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterCompact
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterSkipCr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterEntryCr

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- The combined link's cached-index advance (`crMoveK` as an `lkStep`). -/
theorem lkStep_cr_advance (γ : ApplyNames) (γr : ReadNames) (γw : GName) (k0 : Nat) (γil : GName)
    (s : ApplyState) (i : w64) :
    lkStep γ (crLink (GF := GF) γr γw k0 γil) iprop(True) s { s with k := i } := by
  unfold lkStep
  iintro H
  icases crMoveK γ γw γr k0 γil s i $$ H with ⟨-, HL⟩
  imodintro; iexact HL

/-- **The membership operations at the combined writer link**, pinned at the boot length, loan set. -/
theorem writerEntryOpsCrBootOpt (γil : GName) (qo : Option Qp) (W : WriterPr GF := .ordinary) :
    EntryLinkOps (GF := GF) (fun γr _ lw => crLink γr lw γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo true where
  move γ γr _ lw := crMoveK γ lw γr γr.raft.raft.boot.length γil
  advance γ γr _ lw := lkStep_cr_advance γ γr lw γr.raft.raft.boot.length γil
  skip γ s i γr γw E k0 A m hp hi hlt hlen hid cm ht hd hc hc0 := by
    iintro #Hinv #Hp #Hlog #Hlb Hst
    ihave #HlbA := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append A [m]) $$ Hlb
    ihave %hbk1 := restModelAt_bk_inv γr k0 A hc0 $$ [$Hlog $HlbA]
    have hbk : (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk =
        (restModelAt γr.kv.c0 γr.raft.raft.boot γr.raft.raft.boot.length (γr.raft.pre ++ A)).bk := by
      rw [hbk1, restModelAt_full _ _ _ _ (Nat.le_refl _)]
    rw [hbk] at hc
    iapply skip_done_crOpt qo γ s i γr γw E γr.raft.raft.boot.length γil A m hp hi hlt hlen hid
      (batchMeta_nonNormal γr.kv A m ht) (ilModel_rejected γr γr.raft.raft.boot.length A m cm ht hd hc)
      $$ Hinv Hp Hlb Hst
  close γ TM γr γw E k0 secured A m st ci b rt hlen hpre hid cm ht hd s γa hm d hb f bk bk' hbk hbk' hc0 hTM :=
    writerEntryCr_closeBootOpt secured qo γ TM γr γw E k0 γil A m st ci b rt hlen hpre hid cm ht hd s γa hm d hb f bk bk'
      hbk hbk' hc0 (hTM rfl) W

end Perennial.EtcdGrove.etcd_dist.Skel
