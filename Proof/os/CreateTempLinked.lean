/-
`os.CreateTemp`'s linked result (2026-12-18): its proof over its callees' proofs (`prefixAndSuffix`,
`joinPath`, `nextRandom` over `runtime_rand`'s trusted model, `IsExist`, `OpenFile`'s
`specCreateExclS`), as `GetenvLinked.lean`, for the linking modules of `CreateTemp`'s callers (backend's
`createDefragTmpDB`, snap's `SaveDBFrom`) to use.
-/
module

public import Proof.os.CreateTemp
public import Proof.os.prefixAndSuffix
public import Proof.os.joinPath
public import Proof.os.nextRandom
public import Proof.os.runtime_rand
public import Proof.os.IsExist
public import Proof.os.OpenFileExclS

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

theorem os.nextRandom.wp_linked : os.nextRandom.spec (GF := GF) (hG := hG) :=
  os.nextRandom.wp_proof os.runtime_rand.wp_proof

theorem os.CreateTemp.wp_linkedWith : os.CreateTemp.specWith (GF := GF) (hG := hG) :=
  os.CreateTemp.wp_proofWith os.prefixAndSuffix.wp_proof os.joinPath.wp_proof os.nextRandom.wp_linked
    os.IsExist.wp_proof

theorem os.CreateTemp.wp_linked : os.CreateTemp.spec (GF := GF) (hG := hG) :=
  os.CreateTemp.wp_proof os.prefixAndSuffix.wp_proof os.joinPath.wp_proof os.nextRandom.wp_linked
    os.IsExist.wp_proof os.OpenFile.wp_proofCreateExclS

end linked

end EtcdGrove
end Perennial
