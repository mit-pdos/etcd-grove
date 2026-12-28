/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/CreateSrv.lean` (zp3-walcreate, 2026-12-28), over layer 1's
no-error `Create` (`wal.Create.specNE`) at the server's codec: the client's rename update is layer 1's (`walCreateX_U`);
layer 1's end update only hands `Q1` on; at `Create`'s return the handle is shared (`walOpenWS_alloc`), which fixes the
WAL's record `h`, the history's authority is allocated, and the client's end update is committed there
(`wp_ncfupd_post`, `walHistH_fresh`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.CreateSrv
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Create
public import Proof.go_etcd_io.etcd.server.v3.storage.WalAreaFree
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsHBlank
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HandleShared
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Srv
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Varint
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalMetaBytes

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem wal.Create.wp_proofSrv
    (hCr : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Create.specNE (GF := GF) walSrvP walSrvMr) :
    wal.Create.specSrv (GF := GF) (hG := hG) := by
  intro lg dir mp id cid a Q1 Q2 hne
  iintro %Φ ⟨#Hpkg, #Hz, #Hmp, Hak, HX, Hend⟩ HΦ
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iunfold walAreaFreshFree at Hak
  icases Hak with ⟨%hpa, #Hao, #Hdd, Hpath, Hres, Hcp, Htok⟩
  obtain ⟨hdir, hia, hca, -⟩ := hpa
  subst hdir
  have hf := a.fits
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := walCreatePaths hia hf
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  -- the metadata: not empty, short
  ihave %hl := ownSlice_len mp _ _ $$ Hmp
  have hmdne : walMetaEnc id cid ≠ [] := by rw [walMetaEnc_bytes]; simp
  have hmdlen : (walMetaEnc id cid).length < 2 ^ 41 := by
    rw [walMetaEnc_bytes]
    have h1 := varintEnc_length_w64 (uint.nat id) id.isLt
    have h2 := varintEnc_length_w64 (uint.nat cid) cid.isLt
    simp only [List.length_append, List.length_singleton]
    omega
  have hmp : mp ≠ slice.nil := by
    intro e
    subst e
    have h0 : (walMetaEnc id cid).length = 0 := by rw [hl.1]; rfl
    exact hmdne (List.length_eq_zero_iff.1 h0)
  iapply wp_ncfupd_post _ _ rfl
  wp_apply (hCr lg a.R a.jr a.r a.dir go!"wal" mp (walMetaEnc id cid) 1
      (walCreateX a.dir (walMetaEnc id cid) wal.ExistFalseOk Q1) Q1 (fun i _ => Q1 i) wal.ExistFalseOk
      hia hnm (by have := hf.1; omega) hca hmp hmdlen hmdne walSrvMr_createOk hne hp5 hp1 hp2 hp3 hp4)
    $$ [Hpath Hres Hcp Htok HX] as %wl %err ⟨Hpath, Hres, %he, %j, HQ, Hwf, #Hnm, #Hlen, -, Hpu, Hcp, -⟩
  · iframe Hpath Hres Hcp Htok HX
    iframe #
    isplitr
    · iintro !> HX
      iapply walCreateX_U
      iexact HX
    -- layer 1's end update hands `Q1` on
    iunfold walCreateEnd
    iintro %i %w HQ - - - Hnc
    iauintro
    unfold atomic_acc
    isimp only [texist_nil, tforall_nil, Std.Tele.app]
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ WalFs.walAuMask from Std.LawfulSet.empty_subset)
    iintro Hclose
    isplitr
    · iempintro
    isplit
    · iintro -
      imod Hclose with -
      imodintro
      iframe
    · iintro -
      imod Hclose with -
      imodintro
      iframe
  -- the handle shared: the WAL's record `h`
  iintro Hnc
  ihave Hhdl : WalFs.walHdl a.Sio walSrvP walSrvMr wl a.dir j $$ [Hwf]
  · iunfold WalFs.walHdl; iright; iframe Hwf; ipureintro; exact a.satM
  imod WalFs.walOpenWS_alloc a.Sio walSrvP walSrvMr wl a.dir ⊤ j $$ Hhdl with ⟨%γ, Hws, %hγ⟩
  imod (mono_list_own_alloc (GF := GF) (walDurFresh (walMetaEnc id cid)).H) with ⟨%γh, Ha, -⟩
  subst hγ
  let h : WalH GF := { toWalA := a, inj := inferInstance, w := wl, γ := γ, md := walMetaEnc id cid, γh := γh }
  -- the client's end update, committed here
  have hh : h.toWalA = a ∧ h.γ.inc = γ.inc ∧ h.md = walMetaEnc id cid := ⟨rfl, rfl, rfl⟩
  ihave Hau := Hend $$ %γ.inc %h %hh HQ Hnc
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  isimp only [texist_nil, tforall_nil, Std.Tele.app] at Hacc
  imod (fupd_mask_subseteq (show WalFs.walAuMask ⊆ (⊤ : CoPset) from fun _ _ => CoPset.mem_full)) with Hmc
  imod Hacc with ⟨Hd, Hcl⟩
  icases Hcl with ⟨-, Hco⟩
  imod Hco $$ [Hd Ha] with ⟨Hnc, HQ2⟩
  · iapply walHistH_fresh h
    iframe Hd Hnm Ha
  imod Hmc with -
  imodintro
  iframe Hnc
  iapply HΦ
  isplitr
  · ipureintro; exact he
  iexists h
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl⟩
  isplitl [Hws]
  · iunfold storage.walOpen
    iframe Hws Hlen Hao
  isplitr
  · iunfold walMetaIs; ipureintro; rfl
  isplitl [Hpu]
  · iunfold walPurgeRight; iexact Hpu
  iframe HQ2 Hpath Hres Hcp

end proof

end EtcdGrove
end Perennial
