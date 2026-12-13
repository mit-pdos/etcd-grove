module
public import Proof.go_etcd_io.raft.v3.BootFixFacts
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalOwnerCuts

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist walNz)
open Perennial.EtcdGrove.etcd_dist.Robust (keepTie keepTie_raise bootFixOf_crash)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-W. The code knows the synchronized prefix Hl. The client and the
owner select the actual history H. Their abstract halves determine the
same sequence of reads even when the raw histories differ. -/
theorem ownerHandoff (E : CoPset) (hE : ↑walHistKN ⊆ E) (h : WalH GF) (γs γw : GName)
    (H Hl : WalHist) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ walHistInvK h γs (walAbsPartK γw h.md) -∗ walHistShK γs (1 : Qp).half H -∗
      walAbsU γw (1 : Qp).half (walAbsOfHist h.md Hl Hl.length) ={E}=∗
      walHistShK γs (1 : Qp).half H ∗ walAbsPartK γw h.md H (walNz H).length ∗
      walHistLb h H ∗ ⌜Robust.walReadsOf Hl = Robust.walReadsOf H⌝ := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro #Hinv Hsh Hcode
  iunfold walHistInvK at Hinv
  iinv Hinv with Hi Hclose
  all_goals first | exact hE | skip
  icases Hi with (Hb | Ht)
  rotate_left
  · imod (later_exists_except0 (PROP := IProp GF)) $$ Ht with ⟨%Hf, >Ht⟩
    iexfalso; iapply walHistShK_half_full γs H Hf $$ Hsh Ht
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%Hs2, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%c, Hb⟩
  icases Hb with ⟨>Hr, >Hsh2, >Hab⟩
  ihave %Heq := walHistShK_agree γs _ _ H Hs2 $$ Hsh Hsh2
  subst Heq
  icases walHistH_lb h H true $$ Hr with ⟨Hr, #Hlb⟩
  iunfold walAbsPartK at Hab
  icases Hab with ⟨Hab, %hle⟩
  iunfold walAbsU at Hcode
  isimp only [walAbsOfHist, List.take_length] at Hcode
  icombine Hcode Hab gives %Hag
  have hr := (WalAbs.made.inj Hag.2).2.1
  have hz := congrArg List.length hr
  rw [Robust.walReadsOf_length, Robust.walReadsOf_length] at hz
  imod Hclose $$ [Hr Hsh2 Hab] with -
  · inext; ileft; iexists H, c
    iframe Hr Hsh2
    iunfold walAbsPartK
    iframe Hab
    ipureintro; exact hle
  imodintro
  iframe Hsh Hlb
  iunfold walAbsPartK
  rw [hr, hz]
  iframe Hcode
  ipureintro; simp

/-- I-W, I-R. Spend both pending halves once. The allocator receives
the actual store history and boot authority under the store mask. The
state given to the allocator is the one recorded at the original open.
Its receipt closes the running arm of that same invariant. -/
theorem storeR_handoff (E : CoPset) (hW : ↑walStoreRN ⊆ E) (hE : ↑walHistKN ⊆ E ∖ ↑walStoreRN)
    (h : WalH GF) (γs γw γb : GName) (xc : CrashNames) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF)
    [∀ x, Timeless (sd x)] (Hs0 Hl : WalHist) (S0 : RaftState) (Φ : IProp GF) :
    letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W;
    letI : CrashGS GF := hG.goose_localGS.goose_crashGS;
    ⊢ storeInvR h.toWalA γw cl nid sd sloc -∗ histGsR γw γs -∗ histSR γw Hs0 S0 -∗
      storeBindR γw γb xc -∗ walHistInvK h γs (walAbsPartK γw h.md) -∗ walHistShLbK γs Hl -∗
      notCrashed -∗ allocPendR γw (1 : Qp).half -∗ £ 1 -∗
      ghostVar (WalU.auxOf γw).2.1 (1 : Qp).half ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) -∗
      walAbsU γw (1 : Qp).half (walAbsOfHist h.md Hl Hl.length) -∗
      (∀ (H : WalHist) (m : Nat),
        ⌜walRestOkR Hs0 h.md H m (walAbsOfHist h.md H m) ∧ Hl <+: H ∧
          Robust.walReadsOf Hl = Robust.walReadsOf H ∧ (∃ cid, h.md = walMetaEnc nid cid) ∧ cl.bootLen ≤ ((walRead Hs0).getD walFresh).commit⌝ -∗
        storeCertR cl sd (walAbsOfHist h.md H m) -∗ walHistLb h H -∗
        WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m -∗
        walHistShK γs (1 : Qp).half H -∗ walAbsPartK γw h.md H (walNz H).length -∗
        monoNatAuthOwn γb 1 ((walRead Hs0).getD walFresh).commit -∗
        notCrashed -∗ raftState cl nid S0 ={E ∖ ↑walStoreRN}=∗
          notCrashed ∗ storeDurR h.toWalA γw cl nid sd cl.bootLen (storeAnchorR Hs0 nid sloc) ∗ Φ)
      ={E}=∗ notCrashed ∗ allocatedR γw ∗ Φ := by
  letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W
  letI : CrashGS GF := hG.goose_localGS.goose_crashGS
  iintro #Hinv #Hgs #Hsr #Hbind #Hown #Hlb Hnc Hpend Hlc Hpin Hw Halloc
  iunfold storeInvR at Hinv
  imod inv_acc hW $$ Hinv with ⟨Hi, Hclose⟩
  imod (storeBody_elim h.toWalA γw cl nid sd) $$ Hi with (Hb | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases Hb with ⟨%p, %Hs0', %S', %γsh, %id, %cid, %H, %m, Hb, #Hprev, HR⟩
  iunfold storeCoreTR at Hb
  icases Hb with ⟨Hrep, #Hsr', #Hgs', Hct, Hs⟩
  icases ghostVar_agree (WalU.auxOf γw).2.1 _ _ _ _ $$ Hpin Hs with %he
  subst p
  ihave %hag := histSR_agree γw Hs0 Hs0' S0 S' $$ Hsr Hsr'
  obtain ⟨ha, hb⟩ := hag
  subst Hs0' S'
  icases histGsR_agree γw _ _ $$ Hgs Hgs' with %he
  subst γsh
  iunfold storeRaftRL at HR
  icases HR with (⟨HS, Hpre⟩ | ⟨-, #Ha, -⟩)
  rotate_left
  · iexfalso; iapply allocPendR_allocatedR γw _ $$ Hpend Ha
  iunfold walRepRS at Hrep
  icases Hrep with (⟨%σ, %dr, %hbad, -⟩ | ⟨%hp, #Hcert⟩)
  · simp at hbad
  have hmd := hp.2 h.γ.inc h.γh h.md rfl
  iunfold storePreR at Hpre
  icases Hpre with ⟨Hp, Hsh, -, -, %hok⟩
  rw [← hmd] at hok
  ihave %hpre := walHistShK_lb_agree γs _ H Hl $$ Hsh Hlb
  iunfold bootPendingR at Hp
  icases Hp with ⟨Hp, %hboot⟩
  iunfold storePendingR at Hp
  icases Hp with ⟨Hp, %b, %x, #Hbind', Hc⟩
  ihave %he := storeBindR_agree γw γb b xc x $$ Hbind Hbind'
  obtain ⟨he, -⟩ := he
  subst b
  imod allocPendR_shoot γw $$ Hp Hpend with #Ha
  imod ownerHandoff (E ∖ ↑walStoreRN) hE h γs γw H Hl $$ Hown Hsh Hw with ⟨Hsh, Hab, #Hhist, %hr⟩
  ihave Hsy : ▷ WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m $$ []
  · inext
    iunfold storeOwnerR at Hprev
    icases Hprev with (%hno | ⟨%h', %he', #Hsy', -⟩)
    · simp at hno
    obtain ⟨he1, he2⟩ := he'
    simp only [Prod.mk.injEq] at he1
    rw [he1.1]
    iExactEq Hsy'
    rw [he2]
  imod (Timeless.timeless (P := WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m)) $$ Hsy with #Hsy
  imod lc_fupd_elim_later $$ Hlc HS with HS
  imod Halloc $$ %H %m [] [] Hhist Hsy Hsh Hab Hc Hnc HS with ⟨Hnc, Hdur, HΦ⟩
  · ipureintro; exact ⟨hok, hpre, hr, by rw [hmd]; exact hboot⟩
  · rw [hmd]; iexact Hcert
  imod Hclose $$ [Hct Hs Hprev Hdur] with -
  · inext; ileft; iunfold storeCoreR
    iexists ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR), Hs0, S0, γs, id, cid, H, m
    iframe Hprev
    isplitl [Hct Hs]
    · iunfold storeCoreTR; iframe Hct Hs Hsr Hgs
      iunfold walRepRS; iright; iframe Hcert
      ipureintro; exact hp
    iunfold storeRaftR; iright; iframe Ha Hdur
    ipureintro; simp
  imodintro
  iframe Hnc Ha HΦ

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
