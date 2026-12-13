/- Lean-first (no Rocq counterpart). I-B, I-L, I-F. **agy-1's born opener certificate gives the first-start opener's
contract** (T3-open lead 4; ledger 2026-12-13, "`bootstrapBackend.spec`'s first-start certificate is the opener's
lent-authority contract").

`openCertB c L γd` (`DataBornFreshUI`, `FDB.openCertU`), at the born generation `(γf, g)` its pin names, with I-L's
raft-log invariant at the link `ilTLink γr k0 γl`, the empty prefix's bound and the first start's read-name facts,
gives `bootOpenLaw` (`etcdserver/BootOpenLaw.lean`) in the born store's crash mode `openSeedMd c γc g.γb r …`, at
`Pr γ := srvPr γr k0 γ.ph.ls` and any certificate (`HkOk := fun _ => True`):
* `openCertB`'s link input: `lkCertW_il`'s certificate is `ilCert` (live prefix, or the boot prefix of length `n0`
  stored at `n0`); at the first start (`ai0 = 0`) the boot arm is a live one (`ilCert_live_first`), so the wand is
  weakened to `openCertB`'s live-only certificate (`lkCertW_mono`);
* the certificate wand: `srvFloor_seed` at the selected `Hk`'s `liveStageR`, lending `srvLockQ` and returning it;
* the seeding: `srvPr_bootWin` from the empty prefix's bound and the lock's counter half.
Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFreshUI
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenSave
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootOpenLaw

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD)

section lk
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-L. The certificate wand at a weaker certificate. -/
theorem lkCertW_mono (γ : ApplyNames) (Lk : TLink GF) (Pr : GMap GoString BktData → IProp GF)
    (Hc Hc' : GMap GoString BktData → w64 → IProp GF) :
    lkCertW γ Lk Pr Hc ⊢ (□ ∀ v m, Hc v m -∗ Hc' v m) -∗ lkCertW γ Lk Pr Hc' := by
  iintro #H #Hm
  iunfold lkCertW at H
  iunfold lkCertW
  iintro !> %v Hv
  ihave HW := H $$ %v Hv
  iapply commitLkW_wand $$ HW
  iintro !> %m ⟨HPr, #Hc⟩
  iframe HPr
  iintro !>
  iapply Hm $$ Hc

/-- I-L. **At a first start (`ai0 = 0`) I-L's certificate is a live one**: the boot arm's prefix of length `n0`
stored at `n0` is the live arm's prefix ending at `n0`. -/
theorem ilCert_live_first (γr : ReadNames) (k0 n0 : Nat) (hai0 : γr.raft.ai0 = W64 0)
    (v : GMap GoString BktData) (m : w64) :
    ilCert (GF := GF) γr k0 n0 v m ⊢ ∃ B : List EntryModel, srvRLogLb (GF := GF) γr.raft B ∗
      ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B v⌝ := by
  iunfold ilCert
  iintro (H | ⟨%A, #Hlb, %hA⟩)
  · iexact H
  iexists A
  iframe Hlb
  ipureintro
  obtain ⟨hl, hm, hr⟩ := hA
  refine ⟨?_, hr⟩
  rw [hai0]
  have : uint.Z m = (uint.nat m : Int) := by word
  rw [this, hm, ← hl]
  have h0 : uint.Z (W64 0) = 0 := by word
  omega

end lk

section linkCert
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. **The link certificate a first-start open needs of the caller's link `Lk`** (T3-open lead 5): at every
apply protocol `γA`, future physical names `π0` and backend names `γB`, the commit wand of `Lk` certifies the opener's
lock resource `openSeedPr γr k0 π0 γB` (`srvPr` at `π0.ls`) with I-L's certificate at the opened index. What
`openCertB` takes of the link; `ilTLink` has it (`bootLinkCert_il`); the server's actual link at the first start
(`srvLink γ ρ.lw`, `NewServerFreshCore`) does not yet (no counter half: v6 "fold the ILAgree counter half into
srvLink"). -/
def bootLinkCert (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) : IProp GF :=
  iprop(□ ∀ (γA : ApplyNames) (π0 : ApplyPhys) (γB : BNames),
    lkCertW (γA.withPh (futPhys π0 γB)) Lk (openSeedPr γr k0 π0 γB) (ilCert γr k0 (uint.nat π0.m0.1)))

instance bootLinkCert_persistent (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) :
    Persistent (bootLinkCert (GF := GF) Lk γr k0) := by
  unfold bootLinkCert; infer_instance

/-- I-L. `ilTLink` has the link certificate (`openSeed_lkCert`). -/
theorem bootLinkCert_il (γr : ReadNames) (k0 : Nat) (γl : GName) :
    srvRaftLogInv (GF := GF) γr.raft ⊢ bootLinkCert (ilTLink γr k0 γl) γr k0 := by
  iintro #Hinv
  iunfold bootLinkCert
  iintro !> %γA %π0 %γB
  ihave #H := openSeed_lkCert γA π0 γr k0 γl $$ Hinv
  ihave #H1 := H $$ %γB
  iexact H1

end linkCert

section law
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-L, I-F. **`openCertB` gives the first-start opener's contract** (see the file header) in the born store's
crash mode at the cap `γc`, at `Pr γ := srvPr γr k0 γ.ph.ls`. -/
theorem openCertB_bootOpenLaw (c : DataNU) (L : GooseLocalGS GF) (γd γf γc : GName) (g : DataGB) (r : Option Nat)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (P : BParams) (γr : ReadNames) (k0 : Nat) (γl : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (D : Data)
    (hfacts : ciKeys P ∧ storage.hooksParams P ∧ P.Wf ∧ P.limit = storage.openLimit cfg ∧ bkImage.bkPreImage D ∧
      γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0) (hg : gnAtB g γf) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ openCertB c L γd -∗ bornPinD γd γf -∗ srvRaftLogInv (GF := GF) γr.raft -∗ srvRLogLb (GF := GF) γr.raft [] -∗
      □ (∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) -∗
      bootOpenLaw c.cl P (openSeedMd c γc g.γb r IC Out gic gout γt) D (ilTLink γr k0 γl) Ir Q
        (fun γ => srvPr γr k0 γ.ph.ls) (fun _ => True) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨hP, hH, hWf, hlim, hpreD, hraft, hpre, hai0, hc0⟩ := hfacts
  iintro #Hcert #Hpin #Hlog #Hlb #HQm
  iunfold bootOpenLaw
  iintro !> %γA %π0 %gx %bh %ci %lgh %hm #Hp1 #Hp2 #Hp3 #Hp4 #Hbh #Hci #Htp #Hinv -
  ihave #Hlc := openSeed_lkCert γA π0 γr k0 γl $$ Hlog
  ihave #Hlk : iprop(□ ∀ γB : BNames, lkCertW (γA.withPh (futPhys π0 γB)) (ilTLink γr k0 γl) (openSeedPr γr k0 π0 γB)
      (fun v m => iprop(∃ B : List EntryModel, srvRLogLb (GF := GF) γr.raft B ∗
        ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B v⌝))) $$ []
  · iintro !> %γB
    ihave #H1 := Hlc $$ %γB
    iapply lkCertW_mono $$ H1
    iintro !> %v %m Hc
    iapply ilCert_live_first γr k0 _ hai0 v m $$ Hc
  iunfold openCertB at Hcert
  ihave Hc1 := Hcert $$ %γf %g %cfg %P %(mvcc.api.mvccW gx) %γA %π0 %(ilTLink γr k0 γl) %Ir %Q %bh %ci %lgh %γr %k0 %D
    Hpin [] [] Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv Hlog Hlb HQm Hlk
  · ipureintro; exact hg
  · ipureintro; exact ⟨hP, hH, hWf, hlim, hm, hpreD, hraft, hpre, hai0, hc0⟩
  imod Hc1 with ⟨%Hk, #Hhk, #Hlive⟩
  imodintro
  iexists Hk
  isplitr
  · ipureintro; trivial
  isplitr
  · iExactEq Hhk; rfl
  isplitr
  · iintro !> %i0 %γB Hq
    ihave #Hst := Hlive $$ %γB
    icases srvFloor_seed c γc g.γb r γA (futPhys π0 γB) γB P hP (mvcc.api.mvccW gx) (Ir γB) (Q γB)
      (openSeedPr γr k0 π0 γB) (Hk γB) D hm $$ [Hq Hst] with ⟨Hq, %Last, %hLt, HL0, #Hlaw⟩
    · iframe Hq Hst
    imodintro
    iframe Hq
    isimp only [openSeedMd, BModeF.at, kbIcMR]
    iexists Last
    isplitr
    · ipureintro; exact hLt
    isplitl [HL0]
    · iexact HL0
    iExactEq Hlaw; rfl
  iintro !> %γB Hls
  iapply srvPr_bootWin γr k0 π0.ls (rbData P D) hpre hc0 (bootWinOk_rbData_pre P hpreD)
  iframe Hlb Hls

/-- I-B, I-L, I-F. **`openCertB` gives the first-start opener's contract at any link with the link certificate**
(`openCertB_bootOpenLaw` without fixing the link to `ilTLink`): the caller's `Lk` and `bootLinkCert Lk γr k0`. -/
theorem openCertB_bootOpenLawL (c : DataNU) (L : GooseLocalGS GF) (γd γf γc : GName) (g : DataGB) (r : Option Nat)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (P : BParams) (γr : ReadNames) (k0 : Nat)
    (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (D : Data)
    (hfacts : ciKeys P ∧ storage.hooksParams P ∧ P.Wf ∧ P.limit = storage.openLimit cfg ∧ bkImage.bkPreImage D ∧
      γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0) (hg : gnAtB g γf) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ openCertB c L γd -∗ bornPinD γd γf -∗ srvRaftLogInv (GF := GF) γr.raft -∗ srvRLogLb (GF := GF) γr.raft [] -∗
      □ (∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) -∗
      bootLinkCert Lk γr k0 -∗
      bootOpenLaw c.cl P (openSeedMd c γc g.γb r IC Out gic gout γt) D Lk Ir Q
        (fun γ => srvPr γr k0 γ.ph.ls) (fun _ => True) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨hP, hH, hWf, hlim, hpreD, hraft, hpre, hai0, hc0⟩ := hfacts
  iintro #Hcert #Hpin #Hlog #Hlb #HQm #HLc
  iunfold bootOpenLaw
  iintro !> %γA %π0 %gx %bh %ci %lgh %hm #Hp1 #Hp2 #Hp3 #Hp4 #Hbh #Hci #Htp #Hinv -
  ihave #Hlk : iprop(□ ∀ γB : BNames, lkCertW (γA.withPh (futPhys π0 γB)) Lk (openSeedPr γr k0 π0 γB)
      (fun v m => iprop(∃ B : List EntryModel, srvRLogLb (GF := GF) γr.raft B ∗
        ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B v⌝))) $$ []
  · iintro !> %γB
    iunfold bootLinkCert at HLc
    ihave #H1 := HLc $$ %γA %π0 %γB
    iapply lkCertW_mono $$ H1
    iintro !> %v %m Hc
    iapply ilCert_live_first γr k0 _ hai0 v m $$ Hc
  iunfold openCertB at Hcert
  ihave Hc1 := Hcert $$ %γf %g %cfg %P %(mvcc.api.mvccW gx) %γA %π0 %Lk %Ir %Q %bh %ci %lgh %γr %k0 %D
    Hpin [] [] Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv Hlog Hlb HQm Hlk
  · ipureintro; exact hg
  · ipureintro; exact ⟨hP, hH, hWf, hlim, hm, hpreD, hraft, hpre, hai0, hc0⟩
  imod Hc1 with ⟨%Hk, #Hhk, #Hlive⟩
  imodintro
  iexists Hk
  isplitr
  · ipureintro; trivial
  isplitr
  · iExactEq Hhk; rfl
  isplitr
  · iintro !> %i0 %γB Hq
    ihave #Hst := Hlive $$ %γB
    icases srvFloor_seed c γc g.γb r γA (futPhys π0 γB) γB P hP (mvcc.api.mvccW gx) (Ir γB) (Q γB)
      (openSeedPr γr k0 π0 γB) (Hk γB) D hm $$ [Hq Hst] with ⟨Hq, %Last, %hLt, HL0, #Hlaw⟩
    · iframe Hq Hst
    imodintro
    iframe Hq
    isimp only [openSeedMd, BModeF.at, kbIcMR]
    iexists Last
    isplitr
    · ipureintro; exact hLt
    isplitl [HL0]
    · iexact HL0
    iExactEq Hlaw; rfl
  iintro !> %γB Hls
  iapply srvPr_bootWin γr k0 π0.ls (rbData P D) hpre hc0 (bootWinOk_rbData_pre P hpreD)
  iframe Hlb Hls

end law

end Skel
end etcd_dist
end EtcdGrove
end Perennial
