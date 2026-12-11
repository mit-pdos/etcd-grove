/- Lean-first (no Rocq counterpart).

**The custody-dependent rows of `NewServer.specCaseComp`'s post** (d4-hSC tp5, 2026-12-10; #92 7607355847, P5 and P6):
the two post rows that a component custody whose first start is lent (crash mode) cannot hold in their plain form,
each selected by the custody's first-start mode `lent : Option (IProp GF)` (`CompCustody.lent`, `RestartComp.lean`):
`none` the plain start (today's rows, by `rfl`: `srvBuiltSK_none`, `srvKeepK_none`), `some RD` a lent first start
whose stop keeps the image's directory row `RD`.
* `MemberDir.srvBuiltSK lent fr …`, the built part (`fr` the start kind, `true` at a first start; #92 S2): at `none`
  `MemberDir.srvBuiltS`; at a lent restart (`some RD`, `fr = false`) `srvBuiltS`'s at P10's lent mode, `srvBuiltRCL (some
  ⟨RD, Tk⟩)` (some ticket `Tk`); at a lent first start (`some _`, `fr = true`; P6, D6) the lent first start's built part `srvBuiltSL i0 …`, at the backend's crash-mode tag `some i0` (P5, D5): `srvBuiltGL (some i0)`
  (`NewServerLentDefs.lean`: the loop's token less its WAL view, `rnLoopTokPreK`, the view being the lender's; the snapshot
  path's stop channels and path claim at the tag, `srvSnapBootM (some i0)`) and the build gap, at the first start's
  point (`at₀ = 0`), as `NewServer.wp_proofLent` gives them;
* `MemberDir.srvKeepK lent …`, the stop's keep: at `none` `srvStop.keep`; at `some RD` (P5, D5: `imagePart` needs the
  whole `srvRestartDirs`, a lent start's code holds its halves) `srvStop.keepL … RD`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MemberDir
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerLentDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRowsL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapOwnLSnap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLentTie

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
-- (#92 P-HSC 7) the lent restart arm's `SrvLent.Tie` (the member store's certificate law)
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

namespace MemberDir

/-- (#92 7607355847, P5/P6) **A lent first start's built part** at the backend's crash-mode tag `some i0`:
`NewServer.wp_proofLent`'s `srvBuiltGL (some i0)` (the loop's share in keep mode, `rnWalTokLK`; the loop's token less
its WAL view, `rnLoopTokPreK`) and its build gap, at the first start's point (`srvBuiltG_S`'s arguments). (P17, #92
7608668884 route (A)) The snapshot bundle at the member's snapshot directory's removal facts `Rm` (the data store's:
`srvSnapROL Rm`). -/
def srvBuiltSL (i0 : Fs.Ino) (Rm : w64 → IProp GF) (srv : Loc) (γA : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (E₀ : apply.AEnv GF) (id : w64)
    (γn : NetNames GF) (γk : GName) (γrn : RNNames GF) (b : GoInterface) (N : Nat) : IProp GF :=
  iprop(srvBuiltGL (some i0) Rm srv γA ci TM E ρ ρ.rd
      (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk))
      γrn b (W64 0) (W64 0) bootKVOn N ∗
    srvBuildGap srv γrn ρ.rd.cursor (W64 0) (W64 0))

/-- (#92 7607355847, P5/P6) **The built part at the custody's first-start mode** (`specCaseComp`'s, in place of
`srvBuiltS`): at `none` `srvBuiltS` (`srvBuiltSK_none`, by `rfl`); at a lent first start, the start point's `at₀ = 0`
and `srvBuiltSL` at some crash-mode tag `some i0` (its loop share is keep mode's whatever `LW`). (P17) At some removal
facts `Rm` of the snapshot directory (the data store's, which the custody's lent `NewServer` takes). -/
def srvBuiltSK (lent : Option (IProp GF)) (fr : Bool) (γa : auth.AuthNames) (srv : Loc) (γA : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (E₀ : apply.AEnv GF) (id : w64)
    (γn : NetNames GF) (γk : GName) (γrn : RNNames GF) (b : GoInterface) (at₀ : w64) (A' : List EntryModel)
    (N : Nat) (LW : IProp GF) : IProp GF :=
  match lent, fr with
  | none, _ => srvBuiltS γa srv γA ci TM E ρ E₀ id γn γk γrn b at₀ A' N LW
  | some _, true => iprop(⌜at₀ = W64 0⌝ ∗ ∃ (i0 : Fs.Ino) (Rm : w64 → IProp GF),
      srvBuiltSL i0 Rm srv γA ci TM E ρ E₀ id γn γk γrn b N)
  -- (#92 S2, E OK 7615424385) a lent restart: `srvBuiltS` at P10's lent mode (`srvBuiltRCL`), at the restart's start
  -- point `at₀`/`A'`, some ticket `Tk`, monotone in the applied index (amendment (i), E OK 7616536106: the lent
  -- `Start` reads `L.TkMono`). (integ, 2026-12-11) The mode's other fields `Mem`/`Sv` (rmopt's `SrvLent`, #92
  -- 7616738695) existential with them.
  | some RD, false => iprop(∃ Ls : SrvLent GF,
      -- (#92 P-HSC 7, defect 7) the mode is at the custody's row `RD`, and carries what the lent `Start`
      -- (`EtcdServer.wp_StartL`) takes of it: its ticket monotone, the floor raise, the tie to the member's store
      ⌜Ls.RD = RD ∧ Ls.TkMono ∧ SrvLent.rmOpt (some Ls) ∧ Ls.Tie ∧
        -- (integ) the mode's member guarantee at the start's read names (rmopt's `srvStop.keepML`, which the slot
        -- carries)
        Ls.Mem srv (srvErM ρ E₀ (W64 0) (W64 0) (startKV ρ.rd.kv A') id (srvTrKey γn γk) (srvTrStopK γk)).γr γrn.id
          γrn.commit0⌝ ∗
      srvBuiltRCL (some Ls) (.on γa) srv γA ci TM E ρ ρ.rd
        (srvErM ρ E₀ (W64 0) (W64 0) (startKV ρ.rd.kv A') id (srvTrKey γn γk) (srvTrStopK γk))
        γrn b (W64 0) at₀ (W64 0) (startKV ρ.rd.kv A') N LW)

theorem srvBuiltSK_none (fr : Bool) (γa : auth.AuthNames) (srv : Loc) (γA : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (E₀ : apply.AEnv GF) (id : w64)
    (γn : NetNames GF) (γk : GName) (γrn : RNNames GF) (b : GoInterface) (at₀ : w64) (A' : List EntryModel)
    (N : Nat) (LW : IProp GF) :
    srvBuiltSK (GF := GF) none fr γa srv γA ci TM E ρ E₀ id γn γk γrn b at₀ A' N LW =
      srvBuiltS γa srv γA ci TM E ρ E₀ id γn γk γrn b at₀ A' N LW := rfl

/-- (#92 7607355847, P5) **The stop's keep at the custody's first-start mode** (`specCaseComp`'s, in place of
`srvStop.keep`): at `none` `srvStop.keep` (`srvKeepK_none`, by `rfl`); at a lent first start `srvStop.keepL … RD`, at
the custody's image directory row `RD`. -/
def srvKeepK (lent : Option (IProp GF)) (srv : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) : IProp GF :=
  match lent with
  | none => srvStop.keep srv cfg E γrn γk
  | some RD => srvStop.keepL srv cfg E γrn γk RD

theorem srvKeepK_none (srv : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) :
    srvKeepK (GF := GF) none srv cfg E γrn γk = srvStop.keep srv cfg E γrn γk := rfl

end MemberDir

/-- (#92 P-HSC 7, defect 7) **The start modes the lent `Start` is proved at** (`EtcdServer.wp_StartL`'s premises):
any at `none`; at `some L` its ticket monotone, its floor raise and its tie to the member's store. `MemberDiskI.Laws`'
`Pm` at the component custody (the lent restart's built part `srvBuiltSK (some RD) false` carries them). -/
def SrvLent.startOk : Option (SrvLent GF) → Prop
  | none => True
  | some L => L.TkMono ∧ SrvLent.rmOpt (some L) ∧ L.Tie

end rows

end EtcdGrove
end Perennial
