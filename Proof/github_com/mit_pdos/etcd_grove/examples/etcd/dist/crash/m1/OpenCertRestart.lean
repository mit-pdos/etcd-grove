/- Lean-first (no Rocq counterpart). I-B, I-L, I-F. **The restart opener's certificate contract (`openCertBR`)
giving `bootOpenLawR` and `bootOpenLawRF` at `Pr := srvPr`** (W06 `hBootOpen`, 2026-12-13; restart twin of
`OpenCertLaw.lean`).

`bornRestartBootOpenLaw` at `Pr := True, Hk := True` is strictly unprovable because `openSeedMd` (`kbStageB`) must
certify every future commit with `dbCertS c.γ none S`, which needs the real `srvPr` and hook certificate `Hk`
(codex-1 #92 7682413327: "`hBootOpen` at True/True is the same writer problem as fresh `hCert` and needs the same
fix").

* `openCertBR c L`: the restart twin of `openCertB` (`DataBornFreshUI.lean`), replacing `bornPinD` / `gnAtB` /
  `bkImage.bkPreImage D` with `bootClosed γb` (no pre-Create window on restart; `3 ≤ n` already holds) and
  exposing `kvInv γr.raft γr.kv` + `γr.kv.lt.mt = c.γ.mt` (available on restart).
* `bootOpenLawRF_of_const`: a constant mode family `fun _ => md` satisfies `bootOpenLawRF` directly from
  `bootOpenLawR`.
* `openCertBR_bootOpenLawR` / `openCertBR_bootOpenLawRF` / `openCertBR_bootOpenLawRF_fam`: from `openCertBR`,
  `bootClosed γb`, `srvImageM γr.raft.raft (metaIdx D) D`, `srvRaftLogInv`, `kvInv`, `bootLinkCert Lk γr k0`
  (at `P := bootP (storage.openLimit cfg)`), derives `bootOpenLawR` and `bootOpenLawRF` (for both a constant
  `openSeedMd` and any `is`-indexed `openSeedMd` family) at `Pr γ := srvPr γr k0 γ.ph.ls` and
  `HkOk := fun _ => True`, using `ilCert_live_first` (valid at any `π0.m0.1` since `γr.raft.ai0 = 0`),
  `srvFloor_seed`, and `OpenSeed.srvPr_recv` (at `bootKB_P_eq`).

Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertLaw

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD)

section constRF
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-B, I-L. A constant mode family `fun _ => md` satisfies `bootOpenLawRF` directly from `bootOpenLawR`. -/
theorem bootOpenLawRF_of_const (cl : Cluster) (P : BParams) (md : BModeF HasLC.hasLC GF) (D : Data)
    (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (HkOk : (BNames → Data → IProp GF) → Prop) :
    bootOpenLawR (GF := GF) cl P md D Lk Ir Q Pr HkOk ⊢
      bootOpenLawRF cl P (fun _ => md) D Lk Ir Q Pr HkOk := by
  iintro #Hl
  iunfold bootOpenLawR at Hl
  iunfold bootOpenLawRF
  iintro !> %γA %π0 %gx %bh %ci %lgh %hm #Hp1 #Hp2 #Hp3 #Hp4 #Hbh #Hci #Htp #Hinv #Hhk
  imod Hl $$ %γA %π0 %gx %bh %ci %lgh %hm Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv Hhk
    with ⟨%Hk, %hHk, #Hhk2, #Hkb, #Hpr⟩
  imodintro
  iexists Hk
  isplitr
  · ipureintro; exact hHk
  iframe Hhk2 Hpr
  iintro !> %_ %i0 %γB Hq
  iapply Hkb $$ %i0 %γB Hq

end constRF

section law
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-L, I-F. **The restart opener's certificate** (twin of `openCertB` in `DataBornFreshUI.lean`, replacing
`bornPinD` / `gnAtB` / `bkImage.bkPreImage D` with `bootClosed γb` and exposing `kvInv`): at a born stage `γb`
already closed (`3 ≤ n`), selects `Hk` with `hooksOk` and `liveStageR` at `openSeedPr`. -/
def openCertBR (c : DataNU) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(□ ∀ (γb : GName)
      (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
      (P : BParams) (W : IProp GF) (γA : ApplyNames) (π0 : ApplyPhys) (Lk : TLink GF)
      (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
      (bh ci lgh : Loc) (γr : ReadNames) (k0 : Nat) (D : backend.Data),
    bootClosed γb -∗
    ⌜ciKeys P ∧ storage.hooksParams P ∧ P.Wf ∧ P.limit = storage.openLimit cfg ∧
      metaIs D π0.m0 ∧
      γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧
      γr.kv.c0 = W64 0 ∧ γr.kv.lt.mt = c.γ.mt⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooks bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (srvCIP c.cl γA.reg γA.dn) -∗
    srvTermPos c.cl -∗
    inv applyN (consInv γA TRow.triv Lk) -∗
    srvRaftLogInv (GF := GF) γr.raft -∗
    kvInv (GF := GF) γr.raft γr.kv -∗
    □ (∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) -∗
    □ (∀ γB : BNames, lkCertW (γA.withPh (futPhys π0 γB)) Lk (openSeedPr γr k0 π0 γB)
      (fun v m => iprop(∃ B : List EntryModel, srvRLogLb (GF := GF) γr.raft B ∗
        ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B v⌝))) ={⊤}=∗
    ∃ Hk : BNames → backend.Data → IProp GF,
      hooksOk P (fun _ => W) (openSeedPk c.cl γA π0 P Ir Q) (storage.hooksIface bh)
        (openSeedPr γr k0 π0) Hk ∗
      □ (∀ γB : BNames, liveStageR c γb γB P W
        (openSeedPk c.cl γA π0 P Ir Q γB) (openSeedPr γr k0 π0 γB) (Hk γB)))

instance openCertBR_persistent (c : DataNU) (L : GooseLocalGS GF) :
    Persistent (openCertBR (G := G) c L) := by
  unfold openCertBR; infer_instance

/-- I-B, I-L, I-F. **`openCertBR` gives `bootOpenLawRF` for any `is`-indexed `openSeedMd` family** at
`bootP (storage.openLimit cfg)` and `Pr := srvPr`: selects one `Hk` independent of `is`, applies `srvFloor_seed`
for each `is`, and seeds `srvPr` from the restart image (`srvImageM`) via `OpenSeed.srvPr_recv`. -/
theorem openCertBR_bootOpenLawRF_fam (c : DataNU) (L : GooseLocalGS GF) (γb : GName) (r : Option Nat)
    (γc : Fs.Ino → GName) (IC : Fs.Ino → Data → Data → IProp GF) (Out : Fs.Ino → Data → IProp GF)
    (gic gout γt : Fs.Ino → GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γr : ReadNames) (k0 : Nat)
    (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (D : Data)
    (hlim : 0 < sint.Z (storage.openLimit cfg) ∧ sint.Z (storage.openLimit cfg) ≤ 2 ^ 57)
    (hfacts : γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0 ∧
      γr.kv.ch0 = apply.alarmChain true false false ∧ γr.kv.log0 = [[], []] ∧ γr.kv.lt.mt = c.γ.mt) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ openCertBR c L -∗ bootClosed γb -∗
      srvImageM (GF := GF) γr.raft.raft (metaIdx D) D -∗
      srvRaftLogInv (GF := GF) γr.raft -∗ kvInv (GF := GF) γr.raft γr.kv -∗
      □ (∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) -∗
      bootLinkCert Lk γr k0 -∗
      bootOpenLawRF c.cl (bootP (storage.openLimit cfg))
        (fun is => openSeedMd c (γc is) γb r (IC is) (Out is) (gic is) (gout is) (γt is)) D Lk Ir Q
        (fun γ => srvPr γr k0 γ.ph.ls) (fun _ => True) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨hraft, hpre, hai0, hc0, hch0, hlog0, hmt⟩ := hfacts
  let kb : mvcc.KBReal := bootKB Classical.ofNonempty null 0 (storage.openLimit cfg)
  have hkbP : kb.P = bootP (storage.openLimit cfg) := bootKB_P_eq _ _ _ _
  have hp0 := bootKB_P Classical.ofNonempty null 0 (storage.openLimit cfg) hlim.1 hlim.2
  obtain ⟨_, hP, hH, hWf, hlimEq, _⟩ := hp0
  rw [hkbP] at hP hH hWf hlimEq
  iintro #Hcert #Hcl #Himg #Hlog #Hkv #HQm #HLc
  iunfold bootOpenLawRF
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
  iunfold openCertBR at Hcert
  ihave Hc1 := Hcert $$ %γb %cfg %(bootP (storage.openLimit cfg)) %(mvcc.api.mvccW gx) %γA %π0 %Lk %Ir %Q
    %bh %ci %lgh %γr %k0 %D Hcl [] Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv Hlog Hkv HQm Hlk
  · ipureintro; exact ⟨hP, hH, hWf, hlimEq, hm, hraft, hpre, hai0, hc0, hmt⟩
  imod Hc1 with ⟨%Hk, #Hhk, #Hlive⟩
  imodintro
  iexists Hk
  isplitr
  · ipureintro; trivial
  isplitr
  · iExactEq Hhk; rfl
  isplitr
  · iintro !> %is %i0 %γB Hq
    ihave #Hst := Hlive $$ %γB
    icases srvFloor_seed c (γc is) γb r γA (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) hP
      (mvcc.api.mvccW gx) (Ir γB) (Q γB) (openSeedPr γr k0 π0 γB) (Hk γB) D hm
      $$ [Hq Hst] with ⟨Hq, %Last, %hLt, HL0, #Hlaw⟩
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
  have hmi : metaIdx D = π0.m0.1 := metaIdx_of_metaIs hm
  rw [← hkbP]
  iapply srvPr_recv γr k0 kb D π0.m0.1 π0.ls hpre hai0 hc0 hch0 hlog0
  rw [← hmi]
  iframe Himg Hlog Hkv Hls

/-- I-B, I-L, I-F. **`openCertBR` gives `bootOpenLawR` at `bootP (storage.openLimit cfg)` and `Pr := srvPr`**:
replaces `bornRestartBootOpenLaw` (`Pr = True, Hk = True`) with the real `srvPr` + existential `Hk` contract,
seeding `srvPr` from the restart image (`srvImageM`) via `OpenSeed.srvPr_recv`. -/
theorem openCertBR_bootOpenLawR (c : DataNU) (L : GooseLocalGS GF) (γc γb : GName) (r : Option Nat)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γr : ReadNames) (k0 : Nat)
    (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (D : Data)
    (hlim : 0 < sint.Z (storage.openLimit cfg) ∧ sint.Z (storage.openLimit cfg) ≤ 2 ^ 57)
    (hfacts : γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0 ∧
      γr.kv.ch0 = apply.alarmChain true false false ∧ γr.kv.log0 = [[], []] ∧ γr.kv.lt.mt = c.γ.mt) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ openCertBR c L -∗ bootClosed γb -∗
      srvImageM (GF := GF) γr.raft.raft (metaIdx D) D -∗
      srvRaftLogInv (GF := GF) γr.raft -∗ kvInv (GF := GF) γr.raft γr.kv -∗
      □ (∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) -∗
      bootLinkCert Lk γr k0 -∗
      bootOpenLawR c.cl (bootP (storage.openLimit cfg))
        (openSeedMd c γc γb r IC Out gic gout γt) D Lk Ir Q
        (fun γ => srvPr γr k0 γ.ph.ls) (fun _ => True) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hcert #Hcl #Himg #Hlog #Hkv #HQm #HLc
  ihave #Hrf := openCertBR_bootOpenLawRF_fam c L γb r (fun _ => γc) (fun _ => IC) (fun _ => Out)
    (fun _ => gic) (fun _ => gout) (fun _ => γt) cfg γr k0 Lk Ir Q D hlim hfacts $$
    Hcert Hcl Himg Hlog Hkv HQm HLc
  iunfold bootOpenLawRF at Hrf
  iunfold bootOpenLawR
  iintro !> %γA %π0 %gx %bh %ci %lgh %hm #Hp1 #Hp2 #Hp3 #Hp4 #Hbh #Hci #Htp #Hinv #Hhk
  imod Hrf $$ %γA %π0 %gx %bh %ci %lgh %hm Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv Hhk
    with ⟨%Hk, %hHk, #Hhk2, #Hkb, #Hpr⟩
  imodintro
  iexists Hk
  isplitr
  · ipureintro; exact hHk
  iframe Hhk2 Hpr
  iintro !> %i0 %γB Hq
  iapply Hkb $$ %i0 %i0 %γB Hq

/-- I-B, I-L, I-F. **`openCertBR` gives `bootOpenLawRF` for a constant `openSeedMd` mode family**
(`fun _ => openSeedMd c γc γb r …`), at `Pr := srvPr` and `HkOk := fun _ => True`. -/
theorem openCertBR_bootOpenLawRF (c : DataNU) (L : GooseLocalGS GF) (γc γb : GName) (r : Option Nat)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γr : ReadNames) (k0 : Nat)
    (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (D : Data)
    (hlim : 0 < sint.Z (storage.openLimit cfg) ∧ sint.Z (storage.openLimit cfg) ≤ 2 ^ 57)
    (hfacts : γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0 ∧
      γr.kv.ch0 = apply.alarmChain true false false ∧ γr.kv.log0 = [[], []] ∧ γr.kv.lt.mt = c.γ.mt) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ openCertBR c L -∗ bootClosed γb -∗
      srvImageM (GF := GF) γr.raft.raft (metaIdx D) D -∗
      srvRaftLogInv (GF := GF) γr.raft -∗ kvInv (GF := GF) γr.raft γr.kv -∗
      □ (∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) -∗
      bootLinkCert Lk γr k0 -∗
      bootOpenLawRF c.cl (bootP (storage.openLimit cfg))
        (fun _ => openSeedMd c γc γb r IC Out gic gout γt) D Lk Ir Q
        (fun γ => srvPr γr k0 γ.ph.ls) (fun _ => True) :=
  openCertBR_bootOpenLawRF_fam c L γb r (fun _ => γc) (fun _ => IC) (fun _ => Out)
    (fun _ => gic) (fun _ => gout) (fun _ => γt) cfg γr k0 Lk Ir Q D hlim hfacts

end law

end Skel
end etcd_dist
end EtcdGrove
end Perennial
