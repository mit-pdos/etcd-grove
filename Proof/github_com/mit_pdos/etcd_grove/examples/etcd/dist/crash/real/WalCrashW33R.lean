/- Lean-first (no Rocq counterpart).

**The restart store's post-handoff crash keeping the cross-generation record** (I-W; WI-2 (c), WAL lead 12): the
post-handoff arm of `walKeep_crashR_img` (`real/WalCrashW33.lean`) at `RestW := walRestWR`, additive beside it.
`storeR_crash`'s post-handoff disjunct (the store's receipt `storeDurR`, anchored at the store's history at rest and at
the member's snapshot location `sloc`), the store's record `storeRecR` and the member's conversions `walPreConvR` give
`walPreKeepR` at the lent handle (`walPreKeepR_of`), and `walKeep_crashK_imgP` the next generation's at-rest WAL with
its record.

Not yet here: the pre-handoff arms building the record (`storeR_crash`'s, ruling 1), and with them
`walKeep_crashR_imgR`, the whole crash at `RestW := walRestWR`. Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalCrashW33
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalPreRec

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

/-- (I-W, I-R) **The post-handoff crash with the record**: from `storeR_crash`'s post-handoff disjunct (its crash
token, the anchored receipt), the store's record and the member's conversions, `walKeep_crashK_imgP`'s crash: the
next generation's at-rest WAL with its record (`walRestWR`), saved at the member's boot. -/
theorem walKeep_crashR_postR (L L' : GooseLocalGS GF) (ℓ : WalU.WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist)
    (a : WalA GF) (γw γb : GName) (x : CrashNames) (cl : Cluster) (id : w64)
    (sd : w64 → IProp GF) (sloc : Option GName) (WLb : Nat → IProp GF) (QF : GName → w64 → IProp GF) (HN : IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI : CrashGS GF := (atCtx L).goose_crashGS;
    letI := srvAnyStor (GF := GF);
    walKeep_crash.spec (skelK (GF := GF) cl) (SDK sd) WLb HN
      iprop(WalU.walAreaKeepU ℓ a ∗ storeBindR γw γb x ∗ isCluster cl srvClusterN ∗ (□ ∀ j, WLb j -∗ rnCommitLb γb j) ∗
        storeRecR a γw cl QF ∗ walPreConvR sd sloc QF ∗ □ (HN -∗ False))
      iprop((letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walCrashTok) ∗
        nodeCrashTok cl id x ∗
        ∃ Hs0 : WalHist, histAtR γw Hs0 ∗ storeDurR a γw cl id sd cl.bootLen (storeAnchorR Hs0 id sloc))
      iprop(Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ∗
        Fs.osInv (L := atCtx L'))
      iprop(∃ Rd : Fs.Roots, WalU.dataIn L L' Q Rd ℓ.dd V')
      (fun w => iprop(walRestWR L' ℓ cl QF w ∗ ⌜savedBootR cl id w⌝)) (raftProtoX cl id) := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI : CrashGS GF := (atCtx L).goose_crashGS
  letI := srvAnyStor (GF := GF)
  iintro ⟨#Hkp, #Hbind, #Hcl, #Hconvert, #Hrec, #Hcv, #HnoN⟩ ⟨Hct, Hnode, %Hs0, #Hat, Hd⟩ HCW #Hcr
  ihave #Hsh : Fs.osSharedInv (L := atCtx L) a.R $$ []
  · iapply Perennial.EtcdGrove.etcd_dist.Robust.walAreaInv_shared L a (a.has.sem_eq.symm.trans Hf.sem_eq)
    iunfold WalU.walAreaKeepU at Hkp
    icases Hkp with ⟨-, #Hai⟩
    iexact Hai
  iunfold storeDurR at Hd
  icases Hd with ⟨%asm, %γn, %νk, %h, %md, %Hp, %n, %he, #Hbind', #Hdur, #Hhand, Htk, Hstop, #Hsyn, #Hlb, Hlc, #Hboot⟩
  ihave %he' := storeBindR_agree γw γb νk.γc x νk.x $$ Hbind Hbind'
  obtain ⟨rfl, rfl⟩ := he'
  obtain ⟨rfl, rfl, rfl, hrk, hn, ⟨hsl, hnz, hanc⟩, cid, hmd⟩ := he
  subst hsl
  have hk := walKeep_crashK_imgP L L' ℓ Q hQ V' γn id νk h 1 (rnCommitLb νk.γc) QF (fun _ => by iintro H; iexact H)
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
    isplitl
    · iunfold walLentImgK
      iframe Hkp Hct Hsh
      isplitl
      · iunfold walLentAt
        isplitl
        · iexists n, Hp
          iframe Hsyn Hlb
          ipureintro; exact ⟨hn, List.length_pos_iff.2 hnz⟩
        · ipureintro; exact ⟨rfl, id, cid, hmd⟩
      · ipureintro; exact Nat.le_refl _
    · iapply walPreKeepR_of h.toWalA γw γn.cl QF h γn id νk νk.sd (γn.snapLoc id) rfl rfl rfl rfl Hs0 Hp n hanc
      iframe Hrec Hat Hlb Hsyn Hcv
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
    · imodintro; iintro Hn; iexfalso; iapply HnoN $$ Hn
    isplitl; · iexact Hr
    ipureintro; exact hsaved
  imodintro
  iintro %j Hj
  iapply Hlaw $$ %j
  iapply Hconvert $$ %j Hj

#print axioms walKeep_crashR_postR
end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
