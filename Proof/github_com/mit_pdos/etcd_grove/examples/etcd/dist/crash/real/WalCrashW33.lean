/- Lean-first. W33, W77. The restart store's crash at the image interface. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalStoreW33
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalOpenPins
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalDurCommitLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRestCrash

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist SDK walLentAt)

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-W, I-R. Use the externally budgeted credit to open the store. Before
handoff freeze its authority and recover the actual surviving cut. After
handoff the live invariant consumes the credit saved at that step. The crash wand holds for any `HN` (WAL lead 77):
after the handoff the anchor's `0 < bootLen` makes the boot bound synced (`hBoot.2 hb`); before it the store's shared
fact has a synced write (`walRestOkR_syncedPos_law_holds`). -/
theorem walKeep_crashR_img (L L' : GooseLocalGS GF) (ℓ : WalU.WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist)
    (a : WalA GF) (γw γb : GName) (x : CrashNames) (cl : Cluster) (id : w64)
    (sd : w64 → IProp GF) (WLb : Nat → IProp GF) (HN : IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI : CrashGS GF := (atCtx L).goose_crashGS;
    letI := srvAnyStor (GF := GF);
    walKeep_crash.spec (skelK (GF := GF) cl) (SDK sd) WLb HN
      iprop(storeInvR a γw cl id sd sloc ∗ WalU.walAreaKeepU ℓ a ∗ storeBindR γw γb x ∗
        isCluster cl srvClusterN ∗ (□ ∀ j, WLb j -∗ rnCommitLb γb j))
      iprop(£ 1 ∗ token (WalU.auxOf γw).1 ∗ nodeCrashTok cl id x)
      iprop(Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ∗
        Fs.osInv (L := atCtx L'))
      iprop(∃ Rd : Fs.Roots, WalU.dataIn L L' Q Rd ℓ.dd V')
      (fun w => iprop(WalU.walRestW (hG := ⟨G, atCtx L'⟩) ℓ w ∗ ⌜savedBootR cl id w⌝)) (raftProtoX cl id) := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI : CrashGS GF := (atCtx L).goose_crashGS
  letI := srvAnyStor (GF := GF)
  iintro ⟨#Hi, #Hkp, #Hbind, #Hcl, #Hconvert⟩ ⟨Hlc, Htk, Hnode⟩ HCW #Hcr
  ihave #Hsh : Fs.osSharedInv (L := atCtx L) a.R $$ []
  · iapply Perennial.EtcdGrove.etcd_dist.Robust.walAreaInv_shared L a (a.has.sem_eq.symm.trans Hf.sem_eq)
    iunfold WalU.walAreaKeepU at Hkp
    icases Hkp with ⟨-, #Hai⟩
    iexact Hai
  imod storeR_crash (atCtx L') a γw cl id sd ⊤ CoPset.subseteq_top CoPset.subseteq_top CoPset.subseteq_top
    $$ Hi Htk Hcr Hlc with ⟨Hct, (⟨-, %Hs0, -, Hd⟩ | Hpre)⟩
  · iunfold storeDurR at Hd
    icases Hd with ⟨%asm, %γn, %νk, %h, %md, %Hp, %n, %he, #Hbind', #Hdur, #Hhand, Htk, Hstop, #Hsyn, #Hlb, Hlc, #Hboot⟩
    ihave %he' := storeBindR_agree γw γb νk.γc x νk.x $$ Hbind Hbind'
    obtain ⟨rfl, rfl⟩ := he'
    obtain ⟨rfl, rfl, rfl, hrk, hn, ⟨-, hnz, -, hb⟩, cid, hmd⟩ := he
    have hk := walKeep_crashK_img L L' ℓ Q hQ V' γn id νk h 1 (rnCommitLb νk.γc) (fun _ => by iintro H; iexact H)
    unfold walKeep_crash.spec at hk
    imod hk $$ [] [Hlc Htk Hnode Hstop Hct] HCW Hcr with
      ⟨%w, %w', %C, %A, %hok, #HC, #HA, #Hlaw, -, ⟨Hr, %hmeta⟩, HX, HD⟩
    · iframe Hdur Hcl
      iexists γw, md
      iframe Hhand
      ipureintro; exact hrk
    · iframe Hlc Htk Hnode Hstop
      iintro _
      imodintro
      iunfold walLentImgK
      iframe Hkp Hct Hsh
      isplitl
      · iunfold walLentAt
        isplitl
        · iexists n, Hp
          iframe Hsyn Hlb
          ipureintro; exact ⟨hn, List.length_pos_iff.2 hnz⟩
        · ipureintro; exact ⟨rfl, id, cid, hmd⟩
      · ipureintro; exact Nat.le_refl _
    ihave %hBoot := Hlaw $$ %γn.cl.bootLen Hboot
    have hsaved : savedBootR γn.cl id w' := by
      intro σ hσ
      refine ⟨?_, ?_⟩
      · obtain ⟨H, m, rfl⟩ := hmeta
        exact ⟨cid, hmd⟩
      · exact walBoot_le (Perennial.EtcdGrove.Skel.Model.WOk_crash hok.2.1 hok.2.2) hσ
          (Perennial.EtcdGrove.Skel.Model.walDurCommitGe_crash hok.2.2 hBoot.1)
    imodintro
    iexists w, w', C, A
    iframe HC HA HX HD
    isplitr
    · ipureintro; exact hok
    isplitr
    rotate_left
    · isplitr
      · imodintro; iintro -; ipureintro; exact hBoot.2 hb
      isplitl; · iexact Hr
      ipureintro; exact hsaved
    imodintro
    iintro %j Hj
    iapply Hlaw $$ %j
    iapply Hconvert $$ %j Hj
  · icases Hpre with ⟨%Hs0, %H, %md, %m, %hok, Hp, #Hcert, Hcb⟩
    iunfold bootPendingR at Hp
    icases Hp with ⟨Hp, %hboot⟩
    iunfold storePendingR at Hp
    icases Hp with ⟨-, %γb', %x', #Hbind', Hb⟩
    ihave %he := storeBindR_agree γw γb γb' x x' $$ Hbind Hbind'
    obtain ⟨rfl, rfl⟩ := he
    imod rnCommit_freeze γb _ $$ Hb with #Hf
    imod nodeCrash cl srvClusterN id x ⊤ CoPset.subseteq_top $$ Hcl Hcr Hnode with Hv
    icases HCW with ⟨Hrest, #Hos⟩
    imod WalU.walU_crashAreaD L L' ℓ Q hQ V' a.R a $$ Hkp Hct Hcr Hos Hsh Hrest with ⟨Hin, %W', Hcw, HK⟩
    imod Hcb $$ %W' Hcw Hcl Hv with ⟨Hv, %w', %σ', %S', %hw, Hr, HS, Himg⟩
    iunfold storeCertR at Hcert
    icases Hcert with ⟨%C, %A, #HC, %hW, #HA⟩
    imodintro
    iexists (walAbsOfHist md H m), w', C, A
    isplitr
    · ipureintro
      refine ⟨?_, hW, walOf_crash hw.1⟩
      simp [walAbsOfHist]
    rw [show (skelK (GF := GF) cl).Clb C = skelClb cl C from rfl]
    iframe HC HA
    isplitr
    · imodintro
      iintro %j Hj
      ihave #Hlb := Hconvert $$ %j Hj
      ihave %hle := rnCommitFrozen_lb γb _ j $$ Hf Hlb
      ipureintro
      exact ⟨walRestOkR_durCommitGe_law_holds _ _ _ _ _ _ hok hle,
        fun _ => walRestOkR_syncedPos_law_holds _ _ _ _ _ hok⟩
    isplitr
    · imodintro; iintro -; ipureintro; exact walRestOkR_syncedPos_law_holds _ _ _ _ _ hok
    isplitl [HK Hr]
    · isplitl
      · iapply HK $$ %w' Hr
      ipureintro
      intro σ hσ
      have hc := walOf_crash hw.1
      refine ⟨?_, walBoot_le (Perennial.EtcdGrove.Skel.Model.WOk_crash hW hc) hσ
        (Perennial.EtcdGrove.Skel.Model.walDurCommitGe_crash hc
          (walRestOkR_durCommitGe_law_holds _ _ _ _ _ _ hok hboot.2))⟩
      obtain ⟨_, _, _, he⟩ := hw.1
      rw [he]
      exact hboot.1
    isplitl [HS Hv Himg]
    · iapply raftProtoX_of_durAt (S := S') hw.2
      iunfold raftDurAt
      iframe HS Hv Himg
    iexists a.R
    iexact Hin

#print axioms walKeep_crashR_img
end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
