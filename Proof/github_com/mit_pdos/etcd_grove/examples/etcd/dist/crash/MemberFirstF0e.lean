/- Lean-first (no Rocq counterpart).

# hF0e: a crash of a first start with the backend open, before raft's durability moved (hF0e S3, 2026-12-06)

`memberFirstCrashF0e_law_holds`: `memberFirstCrashF0e.law` (`MemberFirstF0.lean`) from the internal law
`memberBackendF0.law` on the open backend keep `KeepB` (its crash, beside the row's `wal.Create` tie, gives the `db`
file left as `dbLeft` at the new generation), by `memberFirstCrashF0_law_holds`'s chain for `e = false`: the areas'
leftovers by `memberAreas_crashLeftG` at `e = true` (the snapshot directory's claim without `db`, whose name the
backend's crash already took: `dbStep_true`), raft's vacancy (`nodeCrash`), the prefix's invariant (`idPfxInv_crash`), a
fresh incarnation key and fresh store names.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberFirstF0
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeepBlankOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace memberCrash

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section f0e
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics fsExt] [FsSemOk] [Hf : HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (hF0e S3) **The tie of the WAL row's `blank` to `wal.Create`'s one-shot `γc`**, as `srvKeepAt`'s
`.first false _ true` row states it (T2, #84 7467838421). -/
def srvCreateTie (k : SrvKN GF) (blank : Bool) : IProp GF :=
  iprop((⌜blank = false⌝ ∗ dghostVar k.γc (DFrac.own 1) (none : Option SrvOpenKeyT)) ∨
    (⌜blank = true⌝ ∗ dghostVar k.γc DFrac.discard (some (srvOpenKey k))))

/-- (hF0e S3, 2026-12-06; internal law) **The open backend keep's crash at a first start before raft's durability**:
from the backend keep `KeepB` at the old generation `L` and the row's `wal.Create` tie at the WAL row's `blank`, its
`crashed` and the crash rest before any file was taken: the inode `i0` the crashed tree names `db` in the snapshot
directory `k.J`, taken out of the crash rest, and the file left as a first start leaves it (`dbLeft i0 blank`, at the
new generation; hNS H7, N4 (d): `dbLeftK`, no interrupted plain `init`). For `KeepB` at the payload `srvKBF`: at `blank = false` the tie's own `γc` refutes the payload's
`γc`-shot branches, leaving `bkPreImage`, and the crash's file (`fileHoldsMDurCI`) is `dbLeft`'s; at `blank = true`
`dbLeft` takes any image. -/
abbrev memberBackendF0.law (KeepB : GooseLocalGS GF → SrvKN GF → IProp GF) : Prop :=
  ∀ (L L' : GooseLocalGS GF) (V' : Hist) (k : SrvKN GF) (Q : OsState → OsState → Prop) (blank : Bool),
    (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
    ⊢ KeepB L k -∗ srvCreateTie k blank -∗ crashed (hC := L.goose_crashGS) -∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) [] false V' ={⊤}=∗
      ∃ i0 : Ino, ⌜V'.now.entry k.J go!"db" = some (.file i0)⌝ ∗
        crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) [i0] false V' ∗
        dbLeftK (hG := ⟨G, etcd_dist.atCtx L'⟩) i0 blank

variable [go.BasicIntoValInj] in
/-- (hF0e S3) **The `db` step from the backend's move on**: the backend's crash already took `db`'s file `i0`, under
the snapshot directory `J` that the durable spine from the data directory's root `J0` names (`J0` the root of `dd`,
as the row's `jd`), and left it as `dbLeft`. -/
theorem dbStep_true (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF)
    [semL : @go.Semantics _ L.goose_go_local_context _] (V' : Hist) (E : CoPset) (R : Roots)
    (dd : GoString) (jd J0 J i0 : Ino) (ms : DataSub) (n : Nat) (blank : Bool) (Dd : bbolt.Data) (γc γo γoq γk : GName) (D : List Ino)
    (hjd : (dd, jd) ∈ R) (hR : RootsOk R) :
    DbStep (G := G) Q L L' V' E jd ms n true blank
      iprop(dataDbRow (hG := ⟨G, L⟩) true ms n blank Dd γc γo γoq γk ∗
        (⌜(dd, J0) ∈ R ∧ walk V'.now (.dir J0) [go!"member", go!"snap"] = some (.dir J) ∧
          V'.now.entry J go!"db" = some (.file i0)⌝ ∗ dbLeftK (hG := ⟨G, L'⟩) i0 blank)) D := by
  intro jm js hm hs K Dt _ _ hem hes _ _ _
  iintro ⟨-, %hP, Hdb⟩ Hr
  obtain ⟨hJ0, hw, hdb⟩ := hP
  have e0 : J0 = jd := roots_fst_inj hR.1 hJ0 hjd
  subst e0
  obtain ⟨jm', h1, h2⟩ := walk_two hw
  rw [hem] at h1
  simp only [Option.some.injEq, Node.dir.injEq] at h1
  subst h1
  rw [hes] at h2
  simp only [Option.some.injEq, Node.dir.injEq] at h2
  subst h2
  imodintro
  iexists []
  rw [List.nil_append]
  iframe Hr
  unfold dbLeftAt
  iright; iexists i0; iframe Hdb; ipureintro; exact hdb

variable [go.BasicIntoValInj] in
/-- (hF0e S3, 2026-12-06) **B4-F0 with the backend open, from the backend keep's crash law**: `memberFirstCrashF0e.law`
from `memberBackendF0.law` (`hBF0`), over the WAL's W1 (`hQ`), bbolt's crash premise (`hA1`), the configuration's WAL
directory (`hwd`) and the receipt bound (`hrb`). The old generation's tree first (its roots, the crashed tree well
formed, the snapshot directory's durable spine), then the backend's crash (`db`'s file taken, `dbLeft`), then
`memberFirstCrashF0_law_holds`'s chain at `e = true` (`memberAreas_crashLeftG`, `dbStep_true`). -/
theorem memberFirstCrashF0e_law_holds (C : etcd_dist.MemberCl)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (Q : OsState → OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (hA1 : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir')
    (hrb : ReceiptBoundLe GF (2 ^ 62))
    (hBF0 : memberBackendF0.law KeepB) :
    memberFirstCrashF0e.law C cfg id KeepB KeepBc Q := by
  intro L L' V' hL hL'
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL hL'
  subst hL hL'
  letI hG : HeapGS .hasLC GF := ⟨G, ⟨fl, lc', nh, gs, th, cr⟩⟩
  iintro Hk Hlc #Hcr Hrest Hic #Hosi
  iunfold memberKeepF0e at Hk
  icases Hk with ⟨#Hcf, Hlc2, %r, %γd, %Sr, %kr, %s, %hkr, #Hids, Hk⟩
  simp only [srvKeepAt, Bool.false_eq_true, ↓reduceIte]
  icases Hk with ⟨-, %h, %blank, %hp, Hwk, Hrow, -, ⟨%γc0, %γo0, %γoq0, %γk0, %γdr0, -, Hdk⟩, Hrs, ⟨%x, Htok, -⟩, Hγd, ⟨%k, %hk, #Hsp, HKb, -, Htie⟩⟩
  -- (hNS H4 (4b)) the row's form of the WAL row
  icases Hrow with ⟨%γwr, -, Hrow⟩
  ihave Hrow := walNoSaveR_F h blank _ γwr $$ Hrow
  -- (hNS H7, (d)+F1 amendment (t)) the data row, at `true` from the backend's move on, read at the WAL row's flag
  simp only [Bool.or_true]
  ihave Hdk := dataKeepF_eLower h cfg.DataDir' blank γc0 γo0 γoq0 γk0 γdr0 $$ Hdk
  obtain ⟨hdir, hin, hcl, hsio, hr, -⟩ := hp
  obtain ⟨hkOk, -, hkh, -⟩ := hk
  have hkjd : (cfg.DataDir', k.jd) ∈ h.R := hkh ▸ hkOk.2.2.2.2.2.1
  subst hkh
  -- the WAL area's file-system instance is the program's (`HasExt`'s `sem_eq`)
  obtain ⟨γk, ρo, ⟨⟨ext, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, rt, dir, fits, covP⟩, inj, w, γw, md, γh⟩,
    νk, cid, γb, ki0, Dl, Dn, J, γd', γm, jd, γc, γi, γo, γq, γpf, γrw, γrk, γrdr, γroq⟩ := k
  have hS : Sf = ext := Hf.sem_eq.symm.trans has.sem_eq
  subst hS
  -- the old generation's tree: the roots, the crashed tree well formed, the snapshot directory's spine
  iunfold srvWalKeep at Hwk
  icases Hwk with ⟨Hwi, Hwt, #Hsh⟩
  imod osSharedInv_rootsOk (L := ⟨fl, lc', nh, gs, th, cr⟩) R (E := ⊤) (by simp) $$ Hsh with %hRok
  imod crashRest_treeWf' Q ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ [] false V' R ⊤ (by simp)
    $$ Hsh Hrest with ⟨%hwf, Hrest⟩
  imod osSpineDur_crash Q ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ [] false V' R ⊤ (by simp)
    [go!"member", go!"snap"] jd J $$ Hsh Hrest Hsp with ⟨%hw, Hrest⟩
  obtain ⟨jm, h1, h2⟩ := walk_two hw
  -- the backend's crash: `db`'s file taken, left as `dbLeft`
  iunfold memberKbOf at HKb
  icases HKb with ⟨-, HKB⟩
  imod hBF0 ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ V'
    ⟨γk, ρo, ⟨⟨Sf, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, rt, dir, fits, covP⟩, inj, w, γw, md, γh⟩,
      νk, cid, γb, ki0, Dl, Dn, J, γd', γm, jd, γc, γi, γo, γq, γpf, γrw, γrk, γrdr, γroq⟩ Q blank hA1 $$ HKB [Htie] Hcr Hrest
    with ⟨%i0, %hdb, Hrest, Hdbl⟩
  · iunfold srvCreateTie; iexact Htie
  have hDw : ∀ i ∈ [i0], ¬ WalFs.InAreaDir V'.now jr i := by
    intro i hi
    simp only [List.mem_singleton] at hi
    subst hi
    exact notInArea hwf h1 h2 hr hdb
  have hDd : ∀ i ∈ [i0], ∀ j b, (b ≠ go!"db" ∨ true = false) → V'.now.entry j b ≠ some (.file i) := by
    intro i hi j b hb he
    simp only [List.mem_singleton] at hi
    subst hi
    have e := hwf.2.2.2.2 _ _ _ _ _ hdb he
    rcases hb with hb | hb
    · exact hb e.2.symm
    · cases hb
  -- the areas' leftovers at the new generation
  ihave Hwk : srvWalKeep (hG := ⟨G, etcd_dist.atCtx ⟨fl, lc', nh, gs, th, cr⟩⟩)
      (⟨⟨Sf, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, rt, dir, fits, covP⟩, inj, w, γw, md, γh⟩ : WalH GF)
      $$ [Hwi Hwt]
  · iunfold srvWalKeep; iframe Hwi Hwt Hsh
  imod memberAreas_crashLeftG (G := G) ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩
    ⟨⟨Sf, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, rt, dir, fits, covP⟩, inj, w, γw, md, γh⟩ blank true
    γc0 γo0 γoq0 γk0 γdr0 iprop(⌜(cfg.DataDir', jd) ∈ R ∧ walk V'.now (.dir jd) [go!"member", go!"snap"] = some (.dir J) ∧
      V'.now.entry J go!"db" = some (.file i0)⌝ ∗ dbLeftK (hG := ⟨G, etcd_dist.atCtx ⟨fl', lc', nh', gs', th', cr'⟩⟩) i0 blank)
    cfg.DataDir' ⟨hdir, hin, hcl, hsio⟩ Q hQ V' [i0] hDw hDd hr hrb walSrvMr_encState_lt ⊤
    CoPset.subseteq_top CoPset.subseteq_top CoPset.subseteq_top
    (fun jd' ms n Dd Dx hjd hR => dbStep_true Q _ _ V' ⊤ R cfg.DataDir' jd' jd J i0 ms n blank Dd γc0 γo0 γoq0 γk0 Dx hjd hR)
    $$ Hwk Hrow Hdk [Hdbl] Hcr Hosi Hrest
    with ⟨%D1, Hareas, -, -, -, -, -, -⟩
  · iframe Hdbl; ipureintro; exact ⟨hkjd, hw, hdb⟩
  -- the member's facts
  iunfold memberSlotIds at Hids
  icases Hids with ⟨%hids, #Hpi, #Hnbg⟩
  obtain ⟨hsl, hpok⟩ := hids
  iunfold memberClusterFacts at Hcf
  iunfold etcdstart.clusterFacts at Hcf
  icases Hcf with ⟨#Hsrl, #Hidc, -, -, -, -, -⟩
  ihave #Hcl : isCluster C.γ.cl srvClusterN $$ []
  · iunfold srvRaftLogInv at Hsrl
    icases Hsrl with ⟨-, Hok, -⟩
    iunfold srvClusterOk at Hok
    icases Hok with ⟨Hc, -⟩
    iexact Hc
  -- raft's vacancy back
  letI : CrashGS GF := (⟨fl, lc', nh, gs, th, cr⟩ : GooseLocalGS GF).goose_crashGS
  imod nodeCrash C.γ.cl srvClusterN id x ⊤ CoPset.subseteq_top $$ Hcl Hcr Htok with Hvac
  -- the prefix's invariant at the new generation
  imod (idPfxInv_crash (Gg := G) ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩
      (semL := sem) (semL' := sem) C.gen (idPfxOf (W16 (uint.Z id))))
    $$ Hpi Hic with Hpfx
  -- fresh store names and a fresh incarnation key
  imod newServerNames_alloc (GF := GF) with ⟨%γs, %cok, %rev, Hidx, Hcok, Hrev⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Loc) (V := MemStorNamesRec) with ⟨%reg, Hreg⟩
  imod (idIncarnation_alloc (GF := GF) _ _ _ _ _ srvFloorFacts (idPfxOf (W16 (uint.Z id))) γs.slog ⊤
      CoPset.subseteq_top hpok) $$ Hidc with ⟨%inc, Hent, Hwt, Hkf⟩
  imodintro
  ileft
  iunfold etcd_dist.memberFirstL
  iexists inc, γs.slog, γs, cok, rev, reg
  isplitr; · ipureintro; rfl
  isplitr [Hareas]
  · iunfold etcdstart.memberSliceK
    isplitl [Hent Hkf Hrs Hvac Hγd]
    · iframe Hent Hkf Hnbg Hrs Hvac
      iexists γd
      isplitr; · ipureintro; exact hsl
      iexact Hγd
    iframe Hwt Hidx Hcok Hrev Hreg
    iright; iexact Hpfx
  iunfold wal.bootResLeftD0
  isplitr; · ipureintro; exact hwd
  iexact Hareas

end f0e

end memberCrash
end EtcdGrove
end Perennial

end
