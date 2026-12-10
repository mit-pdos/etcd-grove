/- Lean-first (no Rocq counterpart).

**The WAL part of a plain first start that `wal.Exist` answered `false` on, over a first start's leftovers** (#85 route
A, 2026-12-10). `bootFs.walPart` (the plain first start's) asks the area fresh: `walAbsent`, no WAL at the WAL
directory. Over the leftovers (`wal.bootResLeftD`) `Exist` may answer `false` on a blank WAL whose name is not durable
(`walAreaUnnamedA`; `wal.ExistFalseOk`: `Create`'s window between its rename and the parent's fsync, or its
`cleanupWAL`), and the WAL then stays in the ghost state at the WAL directory. What follows in Go is the fresh path,
whose `wal.Create` takes exactly such a state: `wal.Create.specSrv`'s rename update (`walCreateX … wal.ExistFalseOk`)
is from any view `Exist` may answer `false` on. So `bootLeft.walPartU` keeps the view (`∃ i o, walDirIsI dir i o ∗
⌜ExistFalseOk o⌝`) in place of `walAbsent`, and `bootstrapStorage.spec_freshU` is `bootstrapStorage.spec`'s first
start over it (as `spec_fresh` over `bootFs.walPart`), the plain client's updates served from the view
(`bootLeft.walPartU_split`, `wal.createUs_plain`'s proof from the view). `bootFs.walPart` is an instance
(`bootLeft.walPartU_of_walPart`). Defs tier (lemmas over a spec).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapStorage
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Exist

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The WAL part after `wal.Exist`'s `false` over the leftovers** (see the file header): `bootFs.walPart` with the
WAL directory's view one `Exist` may answer `false` on (no WAL, or a blank unnamed one), at some incarnation, in
place of `walAbsent`: the fresh area's other rows (`walAreaFreshAK`), the crash token, the data directory a root of
the area's roots other than its own root. -/
def bootLeft.walPartU (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
    ∃ a : WalA GF, walAreaFreshAK a (srvWalDirOf cfg.DataDir') ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(WalFs.walCrashTok ∗ ∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI a.dir i o ∗
         ⌜wal.ExistFalseOk o⌝)) ∗
      ⌜∃ jd, (cfg.DataDir', jd) ∈ a.R ∧ cfg.DataDir' ≠ a.r⌝)

/-- The plain WAL part is one (`walAbsent`: the view `none`). -/
theorem bootLeft.walPartU_of_walPart (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    bootFs.walPart (GF := GF) cfg ⊢ bootLeft.walPartU cfg := by
  iintro Hwp
  iunfold bootFs.walPart at Hwp
  icases Hwp with ⟨%Hwd, %a, Hwa, %Hgeo⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  icases (walAreaFreshA_iffK a _).1 $$ Hwa with ⟨Hk, Hct, Hab⟩
  iunfold WalFs.walAbsent at Hab
  icases (WalFs.walDirIs_inc a.dir none).1 $$ Hab with ⟨%i, Hab⟩
  iunfold bootLeft.walPartU
  isplitr
  · ipureintro; exact Hwd
  iexists a
  iframe Hk Hct
  isplitl
  · iexists i, none
    iframe Hab
    ipureintro; exact Or.inl rfl
  · ipureintro; exact Hgeo

/-- **The plain client's updates from a view `Exist` may answer `false` on** (`wal.createUs_plain`'s, the view owned
in place of `walAbsent`): the rename's commits at the view, the end update from `Q1 i` and the crash token. -/
theorem bootLeft.createUs_view (a : WalA GF) (id cid : w64) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walCrashTok ∗ ∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI a.dir i o ∗
       ⌜wal.ExistFalseOk o⌝)) ⊢
      wal.createUs a id cid (wal.plainQ1 a (walMetaEnc id cid)) (wal.plainQ2 a) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨Hct, %i, %o, Hd, %ho⟩
  iunfold wal.createUs
  isplitl [Hd]
  · iapply walCreateX_of_au
    iauintro
    unfold atomic_acc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ WalFs.walAuMask from Std.LawfulSet.empty_subset)
    iintro Hclose
    iexists i, o
    isplitl [Hd]
    · iframe Hd
      ipureintro; exact ho
    isplit
    · iintro ⟨Hd, -⟩
      imod Hclose with -
      imodintro
      iexact Hd
    · iintro Hpost
      imod Hclose with -
      imodintro
      unfold wal.plainQ1
      iexact Hpost
  · iintro %i' %h %hh HQ Hnc
    obtain ⟨rfl, -, -⟩ := hh
    unfold wal.plainQ1
    icases HQ with ⟨Hd, -⟩
    iauintro
    unfold atomic_acc
    isimp only [texist_nil, tforall_nil, Std.Tele.app]
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ WalFs.walAuMask from Std.LawfulSet.empty_subset)
    iintro Hclose
    iframe Hd
    isplit
    · iintro Hd
      imod Hclose with -
      imodintro
      iframe
    · iintro Hh
      imod Hclose with -
      imodintro
      iframe Hnc
      unfold wal.plainQ2
      iframe Hh Hct

/-- **`bootLeft.walPartU` is `bootFs.walPartK` with the plain client's updates** (`bootFs.walPart_split`'s twin). -/
theorem bootLeft.walPartU_split (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64) :
    bootLeft.walPartU (GF := GF) cfg ⊢ ∃ a : WalA GF, bootFs.walPartK cfg a ∗
      wal.createUs a id cid (wal.plainQ1 a (walMetaEnc id cid)) (wal.plainQ2 a) := by
  iintro Hwp
  iunfold bootLeft.walPartU at Hwp
  icases Hwp with ⟨%Hwd, %a, Hk, Hv, %Hgeo⟩
  iexists a
  isplitl [Hk]
  · iunfold bootFs.walPartK
    iframe Hk
    ipureintro; exact ⟨Hwd, Hgeo⟩
  iapply bootLeft.createUs_view a id cid $$ Hv

open Iris.ProofMode in
/-- **`bootstrapStorage.spec`'s first start over `bootLeft.walPartU`** (`bootstrapStorage.spec_fresh`'s twin). -/
theorem bootstrapStorage.spec_freshU (h : bootstrapStorage.spec (GF := GF) (hG := hG)) :
    ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bkl c : Loc) (bc : bootstrappedCluster)
      (dq dqc : DFrac) (cid : w64),
    cfg.UnsafeNoFsync' = false →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗ bootLeft.walPartU cfg ∗ c ↦{dq} bc ∗
        membership.rcCidAddr bc.cl' ↦{dqc} cid }}
      (App (App (App (App (Val (@! bootstrapStorage)) (Val #cfg)) (Val #bkl)) (Val #(null : Loc)))
        (Val #c))
    {{ (s : Loc), RET #s;
        ∃ (sto : bootstrappedStorage) (bw : bootstrappedWAL), s ↦ sto ∗ sto.wal' ↦ bw ∗
          ⌜sto.backend' = bkl ∧ bw.lg' = cfg.Logger' ∧ bw.haveWAL' = false ∧ bw.st' = null ∧
            bw.ents' = slice.nil ∧ bw.snapshot' = null ∧ bw.meta' = null⌝ ∗
          wal.bootOk cfg bc.nodeID' cid bw.w' ∗
          c ↦{dq} bc ∗ membership.rcCidAddr bc.cl' ↦{dqc} cid }} := by
  intro cfg bkl c bc dq dqc cid Hnf
  iintro %Φ ⟨#Hpkg, #Hzlg, Hwp, Hc, Hcid⟩ HΦ
  icases bootLeft.walPartU_split cfg bc.nodeID' cid $$ Hwp with ⟨%a, Hk, Hus⟩
  have h' := h cfg bkl null c bc dq dqc cid (fun _ => Hnf) a (wal.plainQ1 a (walMetaEnc bc.nodeID' cid))
    (wal.plainQ2 a)
  simp only [↓reduceIte] at h'
  iapply h' $$ [Hk Hus Hc Hcid]
  · iframe Hpkg Hzlg Hk Hus Hc Hcid
  iintro !> %s ⟨%sto, %bw, Hs, Hw, %Hbw, Hq, Hc, Hcid⟩
  iapply HΦ
  iexists sto, bw
  iframe Hs Hw Hc Hcid
  isplitr
  · ipureintro; exact Hbw
  iapply wal.bootOkQ_plain
  iexact Hq

end defs

end EtcdGrove
end Perennial
