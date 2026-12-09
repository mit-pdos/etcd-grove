/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M1's WAL component; H7-discard, 2026-12-09).** The WAL store's side of the first start's
laws (`BootFirstComp.lean`, MR8′): `walExistF.law` (`walExistF_holds`) at the WAL side's `Wt` (`walWt`): code's
witness after `Exist`'s `true`, the store probed at the WAL at rest (`walRWP`) or pinned checked on a view `Exist` may
answer either way on (`walRWF … (some …)`), with the area's fresh pieces (the other rows of `compLeftAK`'s arms are
dropped: what follows `true` needs only the fresh pieces), the store, its area invariant and the no-error premise.

Defs tier: definitions and lemmas only.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootFirstComp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalFreshOps

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section exist
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The WAL side after `Exist`'s `true`** (`BtFWal.Wt`): the no-error premise and the directory facts, the area's
fresh pieces, the store and the area's invariant, and code's witness (`walExistOut … true`: probed, or pinned
checked). -/
def walWt (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    (γw γk γhw γtw : GName) : IProp GF :=
  iprop(⌜@Fs.FsNoErr a.ext ∧ a.dir = srvWalDirOf cfg.DataDir' ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
    walAreaFreshAK a (srvWalDirOf cfg.DataDir') ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗
    walAreaInv a ∗ ∃ w : WalAbs, walExistOut γw γk γhw w true)

/-- `compLeftAK`'s four arms give the area's fresh pieces (the blank, unnamed and torn rows lend them,
`walAreaBlankAK_lend` …; the rest dropped). -/
theorem compLeftAK_fresh (a : WalA GF) (dd : GoString) :
    compLeftAK a dd ⊢ walAreaFreshAK a (srvWalDirOf dd) := by
  unfold compLeftAK
  iintro (Hak | Hak | Hak | Hak)
  · iexact Hak
  · icases walAreaBlankAK_lend _ _ $$ Hak with ⟨Hak, -⟩
    iexact Hak
  · icases walAreaUnnamedAK_lend _ _ $$ Hak with ⟨Hak, -⟩
    iexact Hak
  · icases walAreaTornAK_lend _ _ $$ Hak with ⟨Hak, -⟩
    iexact Hak

/-- **`walExistF.law`** at a WAL side whose `Wt` is `walWt`, from `wal.Exist.spec` (through `walFreshExist`). -/
theorem walExistF_holds
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    [go.BasicIntoValInj] (T : BtFWal GF)
    (hT : ∀ cfg a X γw γk γhw γtw, T.Wt cfg a X γw γk γhw γtw = walWt cfg a X γw γk γhw γtw) :
    walExistF.law T := by
  intro cfg a X _ γw γk γhw γtw w had hdd hgap hne
  rw [hdd]
  iintro %Φ ⟨#Hpkg, Hak, Hw, #Hs, #Hai⟩ HΦ
  ihave Hak := compLeftAK_fresh a cfg.DataDir' $$ Hak
  have hfe : @Fs.FsNoErrAt a.ext (srvWalDirOf cfg.DataDir') := by
    have hf := a.fits
    rw [had] at hf
    exact ⟨@Fs.FsNoErr.on a.ext _ hne, ⟨by have := hf.1; omega, hf.2⟩⟩
  wp_apply (walFreshExist hEx a X γw γk γhw γtw w (srvWalDirOf cfg.DataDir') hfe) $$ [Hak Hw]
    as %b ⟨Hak, Hout⟩
  · iframe Hak Hw Hs Hai
  iapply HΦ
  iunfold walExistOut at Hout
  icases Hout with ⟨%hw, %i, %ic, (⟨%hb, Hr⟩ | ⟨%hb, Hr⟩)⟩
  · ileft
    isplitr
    · ipureintro; exact hb
    isplitl [Hak]
    · iunfold bootFs.walPartK
      iframe Hak
      ipureintro; exact ⟨hdd, hgap⟩
    iexists w, i, ic
    iframe Hr
    ipureintro; exact hw
  · iright
    isplitr
    · ipureintro; exact hb
    rw [hT]
    iunfold walWt
    iframe Hak Hs Hai
    isplitr
    · ipureintro; exact ⟨hne, had, hdd⟩
    iexists w
    iunfold walExistOut
    isplitr
    · ipureintro; exact hw
    iexists i, ic
    iright
    isplitr
    · ipureintro; rfl
    iexact Hr

end exist

end Robust
end etcd_dist
end EtcdGrove
end Perennial
