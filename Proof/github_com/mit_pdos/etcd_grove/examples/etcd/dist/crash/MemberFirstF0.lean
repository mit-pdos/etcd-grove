/- Lean-first (no Rocq counterpart).

# B4-F0: a crash of a first start before raft's durability moved (`notes/etcd-crash-b4.md`, S26)

`memberFirstCrashF0_law_holds`: `memberFirstCrashF0.law` from its backend-open case `e = true` (the named hypothesis
`memberFirstCrashF0e.law`, deferred to the crash-aware first `NewServer`: coordinator's decision 2026-12-04, S25's
hard stop) and the case `e = false` proved here: the slot's `.first false s false` row (the WAL area's keep with no
save, the data directory's row with the `db` file in the crash-aware form, raft's initial state with the vacancy's
crash token, the empty snapshot map) gives, at the new generation, the areas' leftovers (`memberAreas_crashLeft`,
whose never-torn wand the row's clean token gives, `hNT` 2026-12-05), raft's vacancy back (`nodeCrash`), the prefix's invariant
(`idPfxInv_crash`), a fresh incarnation key (`idIncarnation_alloc`) and fresh store names: `memberFirstL`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberKeepSlot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberWalBoot

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace memberCrash

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section f0
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics fsExt] [FsSemOk] [Hf : HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **B4-F0's keep with the backend open** (B4 S26): `memberKeepF0` at `e = true` (the backend's keep `Kb` moved
into the slot, `.first false s true`). -/
def memberKeepF0e (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(memberClusterFacts C ∗ £ 1 ∗ ∃ (r γd : GName) (Sr : RaftState) (kr : SrvKeepKey GF) (s : Bool),
    ⌜memberKrOk C.γk kr⌝ ∗ memberSlotIds C id γd L ∗
    srvKeepAt { C.γ with reg := r } id cfg.DataDir' γd Sr (memberKbOf id KeepB L) (memberKbcOf id KeepBc L) kr
      (.first false s true))

/-- **B4-F0 with the backend open** (B4 S26; named law, unproved: deferred to the crash-aware first `NewServer`,
`notes/etcd-crash-b4.md` S25's hard stop, coordinator's decision 2026-12-04): a crash of a first start before raft's
durability moved, after the backend's keep moved into the slot (`e = true`), leaves a first start's leftovers or a
restart's image. Not provable over today's slot: the open backend's keep `KeepB` at `srvKB` holds an image, which a
first start's data is not until `NewServer`'s constructors commit (`bkImgAny_not_fresh`). -/
abbrev memberFirstCrashF0e.law (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (id : w64) (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (Q : OsState → OsState → Prop) : Prop :=
  memberFirstCrash.law C cfg id (memberKeepF0e C cfg id KeepB KeepBc) Q

variable [go.BasicIntoValInj] in
/-- **B4-F0** (B4 S26): the case `e = false` proved (the areas by `memberAreas_crashLeft`, raft's vacancy by
`nodeCrash`, the prefix's invariant by `idPfxInv_crash`, a fresh key by `idIncarnation_alloc`, fresh store names),
the case `e = true` the named hypothesis `hF0e`. Over the WAL's W1 (`hQ`), (hNS H7, N4 T4 rev. 2, 2026-12-08) bbolt's
crash premise (`hA1`: the data row's opened `db`, `dbOpenF_crash`), the configuration's WAL directory
(`hwd`) and the receipt bound (`hrb`) (`hNT`, 2026-12-05: the never-torn hypothesis at every new generation is gone,
`memberFirst_walCrash` gives the clean token). -/
theorem memberFirstCrashF0_law_holds (C : etcd_dist.MemberCl)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (Q : OsState → OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (hA1 : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir')
    (hrb : ReceiptBoundLe GF (2 ^ 62))
    (hF0e : memberFirstCrashF0e.law C cfg id KeepB KeepBc Q) :
    memberFirstCrashF0.law C cfg id KeepB KeepBc Q := by
  intro L L' V' hL hL'
  have he := hF0e L L' V' hL hL'
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL hL'
  subst hL hL'
  letI hG : HeapGS .hasLC GF := ⟨G, ⟨fl, lc', nh, gs, th, cr⟩⟩
  iintro Hk Hlc #Hcr Hrest Hic #Hosi
  iunfold memberKeepF0 at Hk
  icases Hk with ⟨#Hcf, Hlc2, %r, %γd, %Sr, %kr, %s, %e, %hkr, #Hids, Hk⟩
  cases e with
  | true =>
    iapply he $$ [Hlc2 Hk] Hlc Hcr Hrest Hic Hosi
    iunfold memberKeepF0e
    isplitr; · iexact Hcf
    isplitl [Hlc2]; · iexact Hlc2
    iexists r, γd, Sr, kr, s
    isplitr; · ipureintro; exact hkr
    iframe Hids
    iexact Hk
  | false =>
  simp only [srvKeepAt, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
  icases Hk with ⟨-, %h, %blank, %hp, Hwk, Hrow, -, ⟨%γc, %γo, %γoq, %γk, %γdr, -, Hdk⟩, Hrs, ⟨%x, Htok, -⟩, Hγd, -⟩
  -- (hNS H4 (4b)) the row's form of the WAL row
  icases Hrow with ⟨%γwr, -, Hrow⟩
  ihave Hrow := walNoSaveR_F h blank _ γwr $$ Hrow
  obtain ⟨hdir, hin, hcl, hsio, hr, -⟩ := hp
  -- the WAL area's file-system instance is the program's (`HasExt`'s `sem_eq`)
  obtain ⟨⟨ext, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, rt, dir, fits, covP⟩, inj, w, γw, md, γh⟩ := h
  have hS : Sf = ext := Hf.sem_eq.symm.trans has.sem_eq
  subst hS
  -- the areas' leftovers at the new generation
  imod memberAreas_crashLeft (G := G) ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩
    ⟨⟨Sf, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, rt, dir, fits, covP⟩, inj, w, γw, md, γh⟩ blank γc γo γoq γk γdr
    cfg.DataDir' ⟨hdir, hin, hcl, hsio⟩ Q hQ hA1 V' hr hrb walSrvMr_encState_lt $$ Hwk Hrow Hdk Hcr Hosi Hrest
    with ⟨%D1, Hareas, -, -, -, -, -, -⟩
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
  -- `crashed`'s instance is the old generation's (`memberFirstCrash.law`'s `hC`)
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

end f0

end memberCrash
end EtcdGrove
end Perennial

end
