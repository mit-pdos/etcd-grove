/- Lean-first (no Rocq counterpart).

**The P1 gate's crash at the real WAL** (T1 lead 22; W45 P1.d'; I-W, I-R): `WalP1Gate.walP1Crash.spec`, the gate's
`crash` field, proved at the real WAL keep from `walKeep_crashK_img0` (`m1/WalULentImg0.lean`), over one named
interface, `walStartLent0.law`: the producer of `walLentImgK0` (and of the rest of the keep's inputs) from the first
boot's store after `Start`'s bind. Its producer is T1 P1.c′'s (`z4-t1-p1c`, which edits `WalU.storeLent`: the store's
lent arm with the deposited kit, `storeKitU`).

At this realization the crash knows of the kit's history only what the keep's crash law passes to its callback
(`walSnapHistR`): the gate's `floor` (its first-write fact, G2) is a fact of raft's durability at the fresh kit that
`walKeep_crashK`'s callback does not receive yet.

Defs tier: a lemma over hypotheses, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalP1Gate

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalP1Gate

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist SDK)

section real
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The store after `Start` gives the keep's crash inputs** (I-W, I-R; P1.d', T1 lead 22; the named interface, to be
produced by T1 P1.c′ from `WalU.storeLent` and the deposited kit): the store's state after the lend (`Lent`), the
lend's discarded slot naming `md` and the slot `Start`'s bind shot give, at a crash, the WAL `h` raft holds at `md`
(the store slot's `h.md`), with `rk = 0`; raft's durability invariant at it and the cluster's; the kit's crash tokens
(`tk`, the stop) and the vacancy's node token at the kit's `x`; and the store's lent residue at a synced mark `m`
(`walLentImgK0`, mark 0 at a first boot) once the generation has crashed. -/
abbrev walStartLent0.law (L : GooseLocalGS GF) (ℓ : WalU.WalLoc) (γn : SrvRaft) (id : w64)
    (Lent : GName → GName → WalNamesK GF → IProp GF) : Prop :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
  letI := srvStor (GF := GF) γn;
  ∀ γw γf (νk : WalNamesK GF) (md : Robust.WalMeta),
    ⊢ Lent γw γf νk -∗ walHandedK νk γw md -∗ walPinF γf (γw, νk.γc) ={⊤}=∗
      ∃ (h : WalH GF) (m : Nat), ⌜h.md = md ∧ νk.rk = 0⌝ ∗ rnDurInvK γn id νk h ∗ isCluster γn.cl srvClusterN ∗
        token νk.tk ∗ nodeCrashTok γn.cl id νk.x ∗ token νk.ν.stop ∗
        (crashed (hC := (atCtx L).goose_crashGS) -∗ |={⊤}=> walLentImgK0 L ℓ h m)

/-- **The gate's crash at the real WAL** (I-W, I-R; P1.d', T1 lead 22): `walP1Crash.spec` at the generation `L`, the
next generation `L'`, the crash handler's credit as `tokW`, the file system's crash rest as `CW`, the data root's share
as `CD`, raft's crashed state `raftProtoX`, and the keep's history facts `walSnapHistR`: `walKeep_crashK_img0` after
`walStartLent0.law`. -/
theorem walP1Crash_real (L L' : GooseLocalGS GF) (ℓ : WalU.WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (γn : SrvRaft) (id : w64)
    (Lent : GName → GName → WalNamesK GF → IProp GF) (hP : walStartLent0.law L ℓ γn id Lent) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    walP1Crash.spec ⟨⟨G, atCtx L'⟩⟩ ℓ γn.cl Lent iprop(£ 1)
      iprop(Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ∗
        Fs.osInv (L := atCtx L'))
      iprop(∃ Rd : Fs.Roots, WalU.dataIn L L' Q Rd ℓ.dd V')
      (raftProtoX γn.cl id) walSnapHistR := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI := srvStor (GF := GF) γn
  intro γw γf νk md
  iintro ⟨HL, #Hh, #Hpin⟩ Hlc HCW Hcr
  imod hP γw γf νk md $$ HL Hh Hpin with ⟨%h, %m, %hm, #Hinv, #Hcl, Htk, Hnt, Hst, HWS⟩
  obtain ⟨hmd, hrk⟩ := hm
  subst hmd
  have hk := walKeep_crashK_img0 L L' ℓ Q hQ V' γn id νk h m (rnCommitLb νk.γc) (fun _ => by iintro H; iexact H)
  iapply hk $$ [] [Hlc Htk Hnt Hst HWS] HCW Hcr
  · iframe Hinv Hcl
    iexists γw, h.md
    iframe Hh
    ipureintro; exact hrk
  · iframe Hlc Htk Hnt Hst HWS

#print axioms walP1Crash_real

end real

end WalP1Gate
end Skel
end etcd_dist
end EtcdGrove
end Perennial
