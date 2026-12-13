/- Lean-first (no Rocq counterpart).

**The born store as a `SrvStore`** (I-B, I-S, I-L; data-r5 lead 12, 2026-12-13; ledger "`SrvStore`: the live install
over the store's interface"): the fields of `SrvStore` (`etcdserver/SrvStore.lean`) at the born store's restart mode
(`restartDMB`) at the generation `L` and the names `γd γf`: its directories `c.dd`/`c.γsd`, the meta index reader, the
removal facts `rmTB γf (WLb L γf)` and receipt `WLb L γf` (`restartDMB.Rm`/`Cb`), the ticket `bornRunCode … γB i`
(`restartDMB.Tk`). The image certificate `imgS` (at the member, the server's `srvImageM` at the read names), the ticket
in flight `Tkn` (with the client's payload at the image) and the commit obligation `icLaw` are parameters: step C of the live install
defines them with the born store's take, rename, open and durable laws (`SrvStore.take.law`, `SrvStore.install.law`);
the commit obligation `srvLentICB.law` at the store's `(c, γf, γb, r)` is carried by `Tkn`, and `icLaw` is the
cluster's equation (data-r5 lead 13, ledger 2026-12-13). Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartDMB
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvStore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Fs backend

section store
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (I-B, I-S, I-L) **The born store's restart mode as a `SrvStore`** (see the module docstring). -/
def bornSrvStore (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF)
    (L : GooseLocalGS GF) (γd γf : GName) (imgS : w64 → Data → IProp GF)
    (Tkn : Ino → Ino → w64 → Data → IProp GF) (icLaw : Cluster → Prop) :
    SrvStore GF where
  dd := c.dd
  γsd := c.γsd
  img := imgS
  idx D := uint.nat (bkImage.metaIdxOf D)
  Rm := rmTB γf (WLb L γf)
  Tk γB i _ a := bornRunCode c img eqD L γd γf (WLb L γf) γB i a
  Tkn := Tkn
  Cb := WLb L γf
  icLaw := icLaw

/-- (I-S) The born store's index reader is the meta index (`SrvLentAtEq`'s last conjunct). -/
theorem bornSrvStore_idx (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF)
    (L : GooseLocalGS GF) (γd γf : GName) (imgS : w64 → Data → IProp GF)
    (Tkn : Ino → Ino → w64 → Data → IProp GF) (icLaw : Cluster → Prop)
    (D' : Data) (m : MetaCI)
    (h : metaIs D' m) :
    (bornSrvStore c img eqD WLb L γd γf imgS Tkn icLaw).idx D' = uint.nat m.1 := by
  show uint.nat (bkImage.metaIdxOf D') = uint.nat m.1
  rw [bkImage.metaIdxOf_encMeta h.1]

end store

end Skel
end etcd_dist
end EtcdGrove
end Perennial
