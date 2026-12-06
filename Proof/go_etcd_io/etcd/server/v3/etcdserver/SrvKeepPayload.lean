/- Lean-first (no Rocq counterpart).

# The restart slot's payload vocabulary (B4-R, moved down from dist and etcdstart, 2026-12-06)

The definitions `srvKeepAt`'s `.restart false b` arm (`crashK.srvKeepRF`, `SrvKeep.lean`) is written in, moved
here unchanged (names, statements, bodies) so that `SrvKeep.lean` can name them (`notes/etcd-crash-b4r.md`, agent
B4R-W1): `bkImage.metaIdxOf`, `bkImage.srvSnapSd` (from `dist/crash/BackendKeep.lean`), `bkImage.bkTermRow`, `bkImg`,
`bkImgAny`, `bkPayload` (from `dist/crash/BackendImage.lean`), `crashK.srvKBWF`, `crashK.srvKBC` and their
timeless instances (from `dist/crash/CrashImageK.lean`), and `etcdstart.memberRestartFacts` (from
`etcdstart/Restart.lean`). Their lemmas stay where they were.
-/

module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bkImage

open Iris Iris.BI Fs backend

section keeps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- **The consistent index stored in the data `D`** (as `metaTermOf` reads the term): `0` when the `meta` bucket
has no `consistent_index` key, otherwise its value's first 8 bytes, big-endian. The stored index of an image at
`i` (`imageRestAt`'s first row) is `i` (`metaIdxOf_encMeta`). -/
def metaIdxOf (D : Data) : w64 :=
  match dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes with
  | none => W64 0
  | some v => beToU64 (v.take 8)

/-- **The snapshot index `j` is safe to restart from** (K-4, 2026-12-03; the server's `WalNamesK.sd`, the WAL's
hook for its snapshot records, `walSnapDur`): its `.snap.db` is saved in the member's directory `γd` (a received
snapshot), or the backend's durable-index floor `γf` reached `j` (the apply thread's own snapshot, made after the
backend committed at `j`). -/
def srvSnapSd [HeapGS HasLC.hasLC GF] (γd γf : GName) (j : w64) : IProp GF :=
  iprop(snapSaved γd j ∨ monoNatLbOwn γf (uint.nat j))

end keeps

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- **The backend's stored term is the term of the committed entry at its stored index** (T10s3b-12,
`notes/keepguard-optD/t10-t4-impact.md` §3 item 6): of the last entry of the committed prefix `A` the image
is of (`A`'s indices run `ai0 + 1 … i`, so its last entry is the one at `i`). Vacuous for `A = []` (`i = ai0`:
the data this incarnation booted from, whose term row is the crash image's, §3 item 3). Supplied at each
commit by the cindex pair's predicate (§3 item 5: the stored `(k, t)` with `t` the term of committed entry
`k`) and Log Matching between the two committed prefixes. Entry terms are at least 1, so `encMeta` is the
written key. -/
def bkTermRow (A : List EntryModel) (D : Data) : Prop :=
  ∀ e, A.getLast? = some e → dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
    go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes = encMeta e.term

/-- **The image facts of the backend data `D` at index `i`** (T10): a committed prefix `A` of the
server's log reaching `i`, `D`'s rest buckets and stored index (`imageRestAt`), its `Key` bucket mvcc's
image of the KV model of `A` (`mvccImage`), the image's state reachable (`imageStOk`), the membership at
`i` (`confAt`) and the stored `confState` (`confRowW`). `srvCrashImageAt`'s backend rows, without the
file and the snapshot counter. (T10s3b-12, the boot fix (D), `notes/keepguard-optD/t10-t4-impact.md` §3 item 6:
and the stored term is the term of `A`'s last entry, the committed entry at `i`, `bkTermRow`: the supply of the
crash image's guarded term row, which the boot step's term check reads.) -/
def bkImg (γ : SrvRaft) (ρ : ReqNames) (i : w64) (A : List EntryModel) (D : Data) (m : Membership) :
    IProp GF :=
  iprop(srvRLogLb ρ.rd.raft A ∗
    ⌜uint.Z i = uint.Z ρ.rd.raft.ai0 + A.length ∧
      imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) D ∧
      imageStOk (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) ∧ bkTermRow A D⌝ ∗
    (∃ u : Bool, mvcc.api.mvccImage D (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u) ∗
    confAt γ.cl (uint.nat i) m ∗ confRowW γ.cl i D m)

/-- `D` is an image at some index. -/
def bkImgAny (γ : SrvRaft) (ρ : ReqNames) (D : Data) : IProp GF :=
  iprop(∃ (i : w64) (A : List EntryModel) (m : Membership), bkImg γ ρ i A D m)

/-- **The crash payload beside the record `dbCrashKeep γb i0 Dl Dn`** (T10): every data a crash
can leave (`dbCrash`'s `Dl`, `Dn`) is an image. -/
def bkPayload (γ : SrvRaft) (ρ : ReqNames) (Dl Dn : Data) : IProp GF :=
  iprop(□ bkImgAny γ ρ Dl ∗ □ bkImgAny γ ρ Dn)
end defs

end bkImage

namespace crashK

open Iris Iris.BI Fs backend bkImage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section slot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The payload at the floor `D0`** (R4 point 4, `KBStep.lean`; moved here with point 1, the slot's open row passes
it): `srvKBW`'s, with the counters bounded by `D0`'s meta index and every data it names at an index at least
`D0`'s; (R2, decision (4), etcd-grove-03 #50 7440349588) or, in place of the images, the generation `γr` retired
(`srvRetired`: `db` no longer names the file, so its commits need not be images: `applySnapshot`'s late
`oldbe.Close()`, `server.go:1155`). A reader holding the generation's `srvLive γr` refutes that arm
(`srvKBWF_notRetired`). -/
def srvKBWF (γ : SrvRaft) (ρo : ReqNames) (γm γf γr : GName) (D0 Dl Dn : Data) : IProp GF :=
  iprop((srvRetired γr ∨ bkPayload γ ρo Dl Dn ∗
      ⌜uint.nat (metaIdxOf D0) ≤ uint.nat (metaIdxOf Dl) ∧ uint.nat (metaIdxOf D0) ≤ uint.nat (metaIdxOf Dn)⌝) ∗
    (∃ c : Nat, monoNatAuthOwn γm 1 c ∗ ⌜c ≤ uint.nat (metaIdxOf D0) + 1⌝) ∗
    (∃ f : Nat, monoNatAuthOwn γf 1 f ∗ ⌜f ≤ uint.nat (metaIdxOf D0)⌝))

instance bkImgAny_timeless (γ : SrvRaft) (ρ : ReqNames) (D : Data) : Timeless (bkImgAny (GF := GF) γ ρ D) := by
  unfold bkImgAny bkImg confRowW; infer_instance

instance srvKBWF_timeless (γ : SrvRaft) (ρo : ReqNames) (γm γf γr : GName) (D0 Dl Dn : Data) :
    Timeless (srvKBWF (GF := GF) γ ρo γm γf γr D0 Dl Dn) := by
  unfold srvKBWF bkPayload; infer_instance

/-- **The closed payload's timeless part at `D`**: the two counters (`srvKBW D D` is `bkPayload D D` beside it,
`srvKBW_split`). -/
def srvKBC (γm γf : GName) (D : Data) : IProp GF :=
  iprop((∃ c : Nat, monoNatAuthOwn γm 1 c ∗ ⌜c ≤ uint.nat (metaIdxOf D) + 1⌝) ∗
    (∃ f : Nat, monoNatAuthOwn γf 1 f ∗ ⌜f ≤ uint.nat (metaIdxOf D)⌝))

instance srvKBC_timeless (γm γf : GName) (D : Data) : Timeless (srvKBC (GF := GF) γm γf D) := by
  unfold srvKBC; infer_instance

end slot

end crashK

namespace etcdstart

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The cluster's persistent facts a restart reuses** (restart S7.4, P4-a of
`notes/restart-s7-probe.md`, approved by etcd-grove-81 2026-11-14): the persistent part of
`memberBoot` at the stopped incarnation's names `ρ` (auth off, the lease mode `none`, any compaction
mode: the `cmp` removal's A2, 2026-12-06, dropped `ρ.rd.kv.cmp = false`): its pure facts but the stand-in environment's (a restart picks a new one), the server's raft
invariant, the cluster's ids invariant and its id `0` unclaimed, the proposals' mint and the read
contexts' invariant (each over raft's names and the issued map only, which `restartNames` keeps:
`srvPropMint` holds an exclusive authority, so a restart must reuse the stopped one's), and the KV
invariant (`kvInv_restartNames`); (restart S7.4, 2026-11-14) and the stopped incarnation's key
registered (`idKeyFactAt`), from which the claims' invariant gives its prefix good (`idPfxOk`,
`idKeyFact_pfxOk`), what a new incarnation's key needs (`idIncarnation_alloc`). What
`BuildServer.specRestart` takes beside the image; a driver keeps it from the cluster's allocation
(`memberBoot_restartFacts`). -/
def memberRestartFacts (γ : SrvRaft) (ρ : ReqNames) (id : w64) : IProp GF :=
  iprop(⌜ρ.rd.raft = ⟨γ, [], W64 0⟩ ∧
      ρ.rd.kv.c0 = W64 0 ∧ ρ.rd.kv.ch0 = apply.alarmChain false false false ∧
      ρ.rd.kv.log0 = [[], []] ∧ ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) ∧
      lease.runCfg (GF := GF) ρ.rd.kv.lm .none⌝ ∗
    -- (auth-lease S4, 2026-11-16) the cluster outside raft's no-snapshot mode (`RestartNode`'s)
    ⌜¬ clusterNoSnap γ.cl⌝ ∗
    srvRaftLogInv ρ.rd.raft ∗
    idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
    idPfxInv ρ.ids.gen ρ.ids.pfx ∗ idNoZero ρ.ids ∗
    srvPropMint ρ.rd.raft ρ.ids ∗ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗ kvInv ρ.rd.raft ρ.rd.kv ∗
    ∃ x : GName, idKeyFactAt ρ.ids.fs ρ.ids.key x)

end defs

end etcdstart

end EtcdGrove
end Perennial

end
