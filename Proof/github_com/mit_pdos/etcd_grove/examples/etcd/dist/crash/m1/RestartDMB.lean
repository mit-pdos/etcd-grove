/- Lean-first (no Rocq counterpart).

**The born store's restart mode** (I-B, I-S, I-L; Data/K1 lead 15, 2026-12-12; ledger "`RestartDM` at the born
store"; for D61, `dataR.bootstrapBackend.spec`, and W06's `imgRestart.law`): the families `RestartDM` (restart/Ops.lean)
asks of the data store, at the born store's parameters (its names `c`, the image certificates `img`, the snapshot files'
equality `eqD`, the WAL's commit lower bounds `WLb`) and a generation `L` (the store's rows are at its generation's
context, `Robust.atCtxD L`, so the restart walk's seam takes the mode per generation: `KSwalk`'s `DM L`).

* `Qd L γd γf γB i Dn` (`bornRunCode`): code's side of the born store running a backend at the inode `i` (the store at the
  names `γf` carries, `gnAtB`; its invariant `dataStoreB`; code's half of the view at `run`; the running backend's pin
  `g.γK` at the inode `i`), the floor's lower bound at the open data's stored index, and (ledger 97b96341d27; W06's
  `RestartHyps.dSnapDir`, `restartDMB_snapDir`) the snapshot directory's open handle at `Rm`.
* `Tk L γd γf γB i J ai` keeps the run pin at inode i and the member receipt for γd. The ceiling is at most ai.
  Raising ai preserves the ticket by restartDMB_tkMono. The ticket ignores J.
* `RD`: nothing (the born body's `run` arm holds the data root itself; no separate stop-image directory row).
* `Mem L γd γf s γr nid c0`: (review point 3) the raft names are the member's `γ0` up to the registry, and its
  snapshot location for the member is the store's snapshot directory.
* `TkS`: `Tk`'s row with the server's data directory field at the store's directory (review point 3).
* `Rm L γd γf`: (ledger 303b2db0e62, coordinator ruling 2 option (i), on 97b96341d27; ledger d5730d0312c) the
  generation's removal facts `rmTB γf (WLb L γf)`: the live removal law (the floor and the WAL's bound), which `rmOpt`
  gives below the applied index without a per-index release witness, or a live install's take; the generation's
  snapshot directory's invariant is at them (`dirHB`).

The live SD evidence (`restartDMB_sd`): `Qd` gives the record certificate `SDK (srvSnapSd γsd γf)` at the open data's
stored index, by the floor (`srvSnapSd`'s second disjunct).

Producer obligations (open, named here): D61 at `R.CodeD = CodeDB c img eqD` and `R.SD = SDK (srvSnapSd c.γsd γf)`
(`realSD`): `dataR.bootstrapBackend.spec R W (restartDMB c img eqD WLb hG.goose_localGS)`.

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.KSwalk
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalKeepK

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend

section mode
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. The take ticket keeps the installed handle at the same
retirement name as the running view, including the actual writer guard. -/
def runWriterB (c : DataNU) (L : GooseLocalGS GF) (γf γs : GName)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (owner : Option GName) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  match owner with
  | none => runHBAt c L γf γs r γB
  | some ρ =>
    iprop(∃ (P : BParams) (W Pk Pkh A : IProp GF) (Pr : GMap GoString BktData → IProp GF)
      (IC : Data → Data → IProp GF) (Hk : Data → IProp GF) (gic gout : GName),
      ⌜Timeless A⌝ ∗ cmtInvKcH γB P W Pk Pkh Pr
        (fun Dl Dn => iprop(srvRetired ρ ∨ A ∗ kbStageB c r.2.2.2 γs r.2.2.1 Dl Dn))
        IC (fun D => iprop(srvRetired ρ ∨ monoNatLbOwn r.2.2.2 (uint.nat (metaIdx D)))) gic gout r.1 Hk)

instance runWriterB_persistent (c : DataNU) (L : GooseLocalGS GF) (γf γs : GName)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (owner : Option GName) :
    Persistent (runWriterB c L γf γs r γB owner) := by
  cases owner <;> simp only [runWriterB] <;> infer_instance

/-- Once the first defrag has exchanged the token, the selected writer
carries the live commit invariant directly. Both fresh and restart writers
can forget their private guard here. The open record still names the
original file, so we never ask it for the current inode. -/
theorem runWriterB_crash (c : DataNU) (L : GooseLocalGS GF) (γf γs : GName)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (ρ : GName) (cur : Ino) :
    letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
    runWriterB c L γf γs r γB (some ρ) ∗ srvLive ρ ∗
      backend.inoHold γB.db r.2.1 (gqOf r.1) cur ⊢
      runCrashB L cur (kbStageB c r.2.2.2 γs r.2.2.1) r.1 := by
  letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  simp only [runWriterB, runCrashB]
  iintro ⟨⟨%P, %W, %Pk, %Pkh, %A, %Pr, %IC, %Hk, %gic, %gout, -, #Hci⟩, Hl, Hhold⟩
  ileft
  iexists γB, r.2.1, P, W, Pk, Pkh, IC,
    (fun D => iprop(srvRetired (GF := GF) ρ ∨ monoNatLbOwn r.2.2.2 (uint.nat (metaIdx D)))),
    gic, gout, Hk, Pr,
    (fun Dl Dn => iprop(srvRetired ρ ∨ A ∗ kbStageB c r.2.2.2 γs r.2.2.1 Dl Dn))
  iframe Hci Hhold
  iintro %Dl %Dn HK
  icases HK with (#Hr | ⟨-, HK⟩)
  · iunfold srvLive at Hl
    iunfold srvRetired at Hr
    ihave %he := dghostVar_agree ρ false _ true _ $$ Hl Hr
    exact absurd he (by decide)
  iexact HK

/-- (I-B, I-L) **Code's side of the born store running a backend at the inode `i`** (`RestartDM.Qd`, `Tk`'s rows):
the store's names `g` carried by `γf`, its invariant, code's half of the view at `run` (at a ceiling `u ≤ uint.nat a`, ledger
"P2": code's bound on it is the server ticket's, step D) at the running backend's pin `r` at the inode `i` (ledger
"the running backend's pin in the view", data-r5 lead 8: the arm's registry entry is at the same `r`), and (ledger
"rmOpt's store side", data-r5 lead 7) a persistent copy of the pinned backend's handles at its names `γB` (`runHBAt`: its commit
invariant, whose sync output is the cap's receipt), read without the registry (ledger "The install ticket indexed by the
backend's names"). -/
def bornRunCode (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (γB : BNames) (i : Ino) (a : w64) (owner : Option GName := none) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∃ (g : DataGB) (u : Nat) (r : GName × Ino × Option Nat × GName),
    ⌜gnAtB g γf ∧ r.2.1 = i ∧ u ≤ uint.nat a⌝ ∗ dataStoreB c img eqD L g γd γf WLb ∗
    ghostVar g.γv (1 : Qp).half (BornPh.running none none u r false owner) ∗ runWriterB c L γf g.γb r γB owner)

/-- I-S. Raising the applied index preserves the same run ceiling. -/
theorem bornRunCode_mono (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (γB : BNames) (i : Ino) (a a' : w64) (hle : uint.Z a ≤ uint.Z a') (owner : Option GName) :
    bornRunCode c img eqD L γd γf WLb γB i a owner ⊢ bornRunCode c img eqD L γd γf WLb γB i a' owner := by
  unfold bornRunCode
  iintro ⟨%g, %u, %r, %hx, Hs, Hv, Hrh⟩
  iexists g, u, r
  iframe Hs Hv Hrh
  ipureintro
  refine ⟨hx.1, hx.2.1, Nat.le_trans hx.2.2 ?_⟩
  have := uint_nat_eq a
  have := uint_nat_eq a'
  omega

/-- I-S, I-B. Both constructors supply the member invariant at this
store's data name. The zero receipt remains available across installs. -/
def bornMember (c : DataNU) (L : GooseLocalGS GF) (γd : GName) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∃ (RH WH RU FU : IProp GF) (id : w64) (γw γc γt γa : GName),
    memberInvU (skelK c.γ.cl) RH WH RU FU c.γ.cl id γw γd γc γt γa ∗ snapAvailR γa 0)

instance bornMember_persistent (c : DataNU) (L : GooseLocalGS GF) (γd : GName) :
    Persistent (bornMember c L γd) := by
  unfold bornMember memberInvU snapAvailR
  infer_instance

/-- I-S, I-B. The live server has the member receipt alongside its
linear backend ticket. The initial open only produces the backend. -/
def bornActive (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (γB : BNames) (i : Ino) (a : w64) : IProp GF :=
  iprop((∃ owner : Option GName, bornRunCode c img eqD L γd γf WLb γB i a owner) ∗ bornMember c L γd)

theorem bornActive_mono (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (γB : BNames) (i : Ino) (a a' : w64) (hle : uint.Z a ≤ uint.Z a') :
    bornActive c img eqD L γd γf WLb γB i a ⊢ bornActive c img eqD L γd γf WLb γB i a' := by
  unfold bornActive
  iintro ⟨⟨%owner, H⟩, #Hm⟩
  iframe Hm
  iexists owner
  iapply bornRunCode_mono c img eqD L γd γf WLb γB i a a' hle owner $$ H

/-- (I-B, I-S, I-L) **The born store's restart mode** at the generation `L` (see the module docstring). -/
def restartDMB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF) (γ0 : SrvRaft)
    (L : GooseLocalGS GF) : RestartDM GF where
  Qd γd γf γB i Dn := iprop(bornRunCode c img eqD L γd γf (WLb L γf) γB i (metaIdx Dn) ∗ monoNatLbOwn γf (uint.nat (metaIdx Dn)) ∗
    snapDirInvH (hG := ⟨G, Robust.atCtxD L⟩) (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb L γf)))
  RD _ _ := iprop(True)
  Tk γd γf γB i _ a := bornActive c img eqD L γd γf (WLb L γf) γB i a
  -- (integrator r4, member-start's (a) change 1) the ticket at the server and raft's restart commit: the born
  -- store's run code does not read them, so it is `Tk`'s row at every `(s, c0)`, with the server's DataDir field
  TkS γd γf s _ γB i _ a := iprop(bornActive c img eqD L γd γf (WLb L γf) γB i a ∗
    -- (review point 3) the server's data directory field, as `bind.law` is given it
    (letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; iprop(srvCfgFieldAddr s go!"DataDir" ↦□ c.dd)))
  -- (review point 3) the member's raft names up to the registry, and its snapshot location the store's directory
  Mem _ _ _ γr nid _ := (∃ r : GName, γr.raft.raft = { γ0 with reg := r }) ∧ γ0.snapLoc nid = some c.γsd
  Rm _ γf k := rmTB γf (WLb L γf) k
  Cb _ γf n := WLb L γf n

/-- (I-S) **The live SD evidence**: the open data's stored index is certified (`srvSnapSd`'s floor disjunct). -/
theorem restartDMB_sd (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF) (γ0 : SrvRaft)
    (L : GooseLocalGS GF) (γd γf γsd : GName) (γB : BNames) (i : Ino) (Dn : backend.Data) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    (restartDMB c img eqD WLb γ0 L).Qd γd γf γB i Dn ⊢
      Robust.SDK (bkImage.srvSnapSd γsd γf) (uint.nat (metaIdx Dn)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  simp only [restartDMB]
  iintro ⟨-, #Hlb, -⟩
  iunfold Robust.SDK
  iright
  iexists metaIdx Dn
  isplitr
  · ipureintro; rfl
  iintro !>
  iunfold bkImage.srvSnapSd
  iright
  iexact Hlb

/-- (I-B) **The born ticket is monotone** in the applied index: the restart walk's mode
`SrvLent.TkMono` (`imgRestart.law`'s conclusion). -/
theorem restartDMB_tkMono (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF) (γ0 : SrvRaft)
    (L : GooseLocalGS GF) (γd γf : GName) :
    ∀ (γB : BNames) (i J : Ino) (a a' : w64), uint.Z a ≤ uint.Z a' →
      (restartDMB c img eqD WLb γ0 L).Tk γd γf γB i J a ⊢ (restartDMB c img eqD WLb γ0 L).Tk γd γf γB i J a' := by
  intro γB i J a a' hle
  exact bornActive_mono c img eqD L γd γf (WLb L γf) γB i a a' hle

/-- (I-S; ledger 97b96341d27) **W06's `RestartHyps.dSnapDir` at the born store**: `Qd` keeps itself and gives the
snapshot directory's open handle at the location `c.γsd`, at the walk's directory `sd'` and images `img'` (the
instantiation's facts: `config.snapDirOf c.dd = sd'`, `img L = img'`, and `P c.γsd` for the raft node's snapshot location,
`γ.snapLoc id = some c.γsd`, as `restartDMB.Mem` states it). -/
theorem restartDMB_snapDir (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF) (γ0 : SrvRaft)
    (L : GooseLocalGS GF) (sd' : GoString) (img' : w64 → backend.Data → IProp GF) (P : GName → Prop)
    (hsd : config.snapDirOf c.dd = sd') (himg : img L = img') (hP : P c.γsd) :
    ∀ (γd γf : GName) (γB : BNames) (i : Ino) (D : backend.Data),
      (restartDMB c img eqD WLb γ0 L).Qd γd γf γB i D ⊢ (restartDMB c img eqD WLb γ0 L).Qd γd γf γB i D ∗
        ∃ γs : GName, ⌜P γs⌝ ∗
          snapDirInvH (hG := ⟨G, Robust.atCtxD L⟩) sd' γs img' ((restartDMB c img eqD WLb γ0 L).Rm γd γf) := by
  intro γd γf γB i D
  subst hsd himg
  simp only [restartDMB]
  iintro ⟨Hc, #Hlb, #Hsd⟩
  iframe Hc Hlb Hsd
  ipureintro; exact hP

end mode

section seam
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (I-B) **The restart walk's seam at the born store has a monotone ticket** (`imgRestart.law`'s
`SrvLent.TkMono ((KS L γw γd γf).modeAt s c0)` at every server `s` and restart commit `c0`, at `KS := KSwalk … (restartDMB …)`). -/
theorem KSwalk_restartDMB_tkMono (R : ImgR GF) (W : RestartWI GF) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (WLb : GooseLocalGS GF → GName → Nat → IProp GF) (γ0 : SrvRaft)
    (Pr : GooseLocalGS GF → GName → WalH GF → StorContents → RaftState → IProp GF)
    (Qo : GooseLocalGS GF → GName → RNNames GF → IProp GF)
    (Qs : GooseLocalGS GF → GName → GName → GName → Fs.Ino → WalH GF → IProp GF)
    (Sd : GooseLocalGS GF → GName → w64 → IProp GF)
    (Hn : GooseLocalGS GF → GName → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (L : GooseLocalGS GF) (γw γd γf : GName) :
    ∀ (s : Loc) (c0 : Nat),
      SrvLent.TkMono ((KSwalk R W (restartDMB c img eqD WLb γ0) Pr Qo Qs Sd Hn cfg γ id L γw γd γf).modeAt s c0) :=
  fun _ _ γB i _ a a' hle => by
    simp only [KSwalk, RestartSeam.modeAt, restartDMB]
    iintro ⟨H, Hdd⟩
    iframe Hdd
    iapply (bornActive_mono c img eqD L γd γf (WLb L γf) γB i a a' hle) $$ H

/-- (I-B) **The restart walk's seam at the born store binds its ticket at the server** (`imgRestart.law`'s
`RestartSeam.bind.law (KS L γw γd γf) cfg.DataDir'`, at `KS := KSwalk … (restartDMB …)`): the born ticket reads neither
the server nor raft's restart commit; `TkS` is its `Tk` row with the server's data directory field, which the bind keeps
(review point 3; the field at the store's directory, `dd = c.dd`). -/
theorem KSwalk_restartDMB_bind (R : ImgR GF) (W : RestartWI GF) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (WLb : GooseLocalGS GF → GName → Nat → IProp GF) (γ0 : SrvRaft)
    (Pr : GooseLocalGS GF → GName → WalH GF → StorContents → RaftState → IProp GF)
    (Qo : GooseLocalGS GF → GName → RNNames GF → IProp GF)
    (Qs : GooseLocalGS GF → GName → GName → GName → Fs.Ino → WalH GF → IProp GF)
    (Sd : GooseLocalGS GF → GName → w64 → IProp GF)
    (Hn : GooseLocalGS GF → GName → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (L : GooseLocalGS GF) (γw γd γf : GName) (dd : GoString) (hdd : dd = c.dd) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
    RestartSeam.bind.law (KSwalk R W (restartDMB c img eqD WLb γ0) Pr Qo Qs Sd Hn cfg γ id L γw γd γf) dd := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  intro s c0 γB i J a
  simp only [KSwalk, restartDMB]
  iintro ⟨#Hdd, H⟩
  imodintro
  subst hdd
  iframe H Hdd

end seam

end Skel
end etcd_dist
end EtcdGrove
end Perennial
