/- Lean-first (no Rocq counterpart).

**The start mode of P10** (d4-hSC, 2026-12-11; #92 7608759900): `Option (SrvLent GF)`, `none` at a plain start and
`some L` at a lent (crash-mode) first start, `L` holding what code keeps of a lent start that the plain rows do not
name: the stop image's directory row `L.RD`, the snapshot install's ticket `L.Tk γB i J ai` (at the current backend's
names `γB` and inode `i`, the directory `J` of code's share of its path and the applied index `ai`), and what the member guarantees of
them, `L.Mem` (a `Prop`: the data store's vocabulary sits above `applyAll`'s spec in the import graph). Shared by piece 1 (`SnapOwnL.lean`:
the rows at the mode, `srvSnapResL`/`srvSnapOwnL` here) and piece 2 (`applySnapshot.specSnapM`/`applyAll.specSnapM` at the mode; the member's ticket
`srvLiveTkS`, `SnapLiveDefs.lean`). Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerLentDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapROL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvEpochSlots

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section mode
variable [GooseExts] [GooseSemantics] [GooseInterp]

/-- **What code keeps at a lent first start beyond the plain rows** (see the file header). -/
structure SrvLent (GF : BundledGFunctors) where
  RD : IProp GF
  /-- (I-B, I-S) The install ticket at the backend's names, its inode, code's path directory and the applied index. -/
  Tk : backend.BNames → Fs.Ino → Fs.Ino → w64 → IProp GF
  /-- What the member guarantees of the mode at the server `s`, its read names, member id and raft's restart commit
  (`applyAll.specSnapM (some L)`'s premise; at the member, its data store: `SrvLentAt`, `SnapLiveDefs.lean`). -/
  Mem : Loc → ReadNames → w64 → Nat → Prop
  /-- The snapshot directory's removal facts (`srvSnapROL`'s `Rm`; at the member the data store's `dataRmG`, P17). -/
  Rm : w64 → IProp GF
  /-- I-S, I-W. What the synced backend supplies at the local snapshot's own index. -/
  Own : w64 → IProp GF
  /-- I-W. The durable WAL commit receipt needed for removing older snapshots. -/
  Cb : Nat → IProp GF
  /-- I-W. The floor raise's positive-WAL witness, read off a non-empty handed log (`rnWalTokA`'s conversion; at the
  member the floor rows' `floorNz γf`). -/
  Hn : IProp GF := iprop(True)
  /-- The application environment's installed lease row for this generation. -/
  rowOk : Option (w64 → GName → Nat → IProp GF) → ReadNames → Prop := fun _ _ => True
  /-- Guarded writers retain the conversion from an entered campaign to a WAL floor. -/
  leaseWal : Bool := false
  /-- A live backend holds the path and a backend-name quarter in a separate cell. -/
  dfSlot : Option (Loc → GName → GName → GoString → Fs.Ino → IProp GF) := none

def SrvLent.rowAt {GF : BundledGFunctors} :
    Option (SrvLent GF) → Option (w64 → GName → Nat → IProp GF) → ReadNames → Prop
  | none => fun _ _ => True
  | some L => L.rowOk

/-- I-W. Mode-specific form of the durable commit receipt, trivial at a plain start. -/
def SrvLent.cbOpt {GF : BundledGFunctors} : Option (SrvLent GF) → Nat → IProp GF
  | none => fun _ => iprop(True)
  | some L => L.Cb

/-- I-W. Mode-specific form of the floor raise's positive-WAL witness, trivial at a plain start. -/
def SrvLent.hnOpt {GF : BundledGFunctors} : Option (SrvLent GF) → IProp GF
  | none => iprop(True)
  | some L => L.Hn

/-- I-S, I-W. The local SaveSnap hook throughout an apply job, trivial at a plain start. -/
def SrvLent.ownOpt {GF : BundledGFunctors} : Option (SrvLent GF) → w64 → IProp GF
  | none => fun _ => iprop(True)
  | some L => L.Own

/-- The ticket is monotone in the applied index (what `srvSnapOwnL_mono` needs at a lent start). -/
def SrvLent.TkMono {GF : BundledGFunctors} (L : SrvLent GF) : Prop :=
  ∀ (γB : backend.BNames) (i J : Fs.Ino) (a a' : w64), uint.Z a ≤ uint.Z a' → L.Tk γB i J a ⊢ L.Tk γB i J a'

/-- `SrvLent.TkMono` at the mode (trivial at `none`). -/
def SrvLent.monoOpt {GF : BundledGFunctors} :
    Option (SrvLent GF) → Prop
  | none => True
  | some L => L.TkMono

end mode

section snap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-- Only the local member can use an entered campaign with the apply
thread's WAL token. The callback returns that token for the next batch. -/
def srvLeaseWal (lent : Option (SrvLent GF)) (γn : RNNames GF) (s : Loc) : IProp GF :=
  match lent with
  | none => iprop(True)
  | some L =>
    if L.leaseWal then
      iprop(srvMemberIDAddr s ↦□ γn.id ∗ ⌜γn.id ≠ W64 0⌝ ∗ □ ∀ q : Qp,
        rnWalTokA γn (srvRAddr s) q L.Own L.Cb L.Hn ∗
          enteredByCluster γn.node.cl γn.id ∗ £ 1 -∗ |NC={⊤}=>
            rnWalTokA γn (srvRAddr s) q L.Own L.Cb L.Hn ∗ L.Hn)
    else iprop(True)

instance (lent : Option (SrvLent GF)) (γn : RNNames GF) (s : Loc) :
    Persistent (srvLeaseWal lent γn s) := by
  unfold srvLeaseWal; split <;> repeat' first | infer_instance | split

/-- The batch job carries the persistent callback alongside its linear WAL share. -/
def srvWalAt (lent : Option (SrvLent GF)) (γn : RNNames GF) (s : Loc) (q : Qp) (γr : ReadNames) : IProp GF :=
  match lent with
  | none => rnWalTokA γn (srvRAddr s) q
  | some L => iprop(rnWalTokA γn (srvRAddr s) q L.Own L.Cb L.Hn ∗
      □ (⌜γr.kv.lm = .revocable⌝ -∗ srvLeaseWal (some L) γn s))

open Iris.ProofMode in
theorem srvWalAt_iff (lent : Option (SrvLent GF)) (γn : RNNames GF) (s : Loc) (q : Qp) (γr : ReadNames) :
    srvWalAt lent γn s q γr ⊣⊢
      rnWalTokA γn (srvRAddr s) q (SrvLent.ownOpt lent) (SrvLent.cbOpt lent) (SrvLent.hnOpt lent) ∗
        □ (⌜γr.kv.lm = .revocable⌝ -∗ srvLeaseWal lent γn s) := by
  cases lent with
  | none =>
    simp only [srvWalAt, SrvLent.ownOpt, SrvLent.cbOpt, SrvLent.hnOpt]
    constructor
    · iintro H; isplitl; · iexact H
      iintro !> %_
      unfold srvLeaseWal; itrivial
    · iintro ⟨H, -⟩; iexact H
  | some L => exact .rfl

/-- (ledger "Amendment D1 held family, layer 2") **The hook lock's held family at the start mode**: the lock's at
`none` (as `srvSnapResL`'s), `TMh` at a lent start. -/
def SrvLent.tmhOpt (lent : Option (SrvLent GF)) (TMs : TMFam GF) (TMh : ApplyNames → TMFam GF) :
    ApplyNames → TMFam GF :=
  match lent with
  | none => fun _ => TMs
  | some _ => TMh

/-- Legacy snapshots own the path. Live snapshots carry the cell and directory pin. -/
def SrvLent.pathAt (L : SrvLent GF) (s : Loc) (γbe γlv : GName)
    (B : backend.BNames) (dd : GoString) (J : Fs.Ino) : IProp GF :=
  match L.dfSlot with
  | none => backend.bPathQ B.db (config.backendPathOf dd) srvRowShare J
  | some slot => slot s γbe γlv dd J

def SrvLent.offAt (L : SrvLent GF) (γbe : GName) : IProp GF :=
  match L.dfSlot with
  | none => srvDfOff γbe
  | some _ => iprop(True)

instance SrvLent.offAt_persistent (L : SrvLent GF) (γbe : GName) :
    Persistent (L.offAt γbe) := by
  unfold SrvLent.offAt
  cases L.dfSlot <;> infer_instance

/-- Backend share `B q` lent out in slots, each with a companion `K`, to the requests, against shares of the live flag, with the right
to take the slots back (#102 item 6, 2026-12-24). -/
def srvEpochLent (γlv : GName) (B : backend.BNames) (q : Qp) : IProp GF :=
  iprop(∃ (γ : EpochNames) (K : IProp GF), ⌜Timeless K⌝ ∗
    isEpochSlots γlv γ iprop(backend.bOpen B (q.divide_even epochSlotN epochSlotN_pos) ∗ K) ∗ epochRight γ)

open Classical in
/-- A live single-voter server can lend its open share to the Snapshot handlers, against
shares of the live flag; the stop, which has the whole flag, takes it back (`srvEpochOpen_stop`). A remote install needs a second voter. -/
def srvEpochOpen (live : Bool) (cl : Cluster) (γlv : GName) (B : backend.BNames) (q : Qp) :
    IProp GF :=
  if live then
    if ∃ id, cl.leaderIds = GMap.listToSet [id] then
      iprop(backend.bOpen B q ∨ srvEpochLent γlv B q)
    else backend.bOpen B q
  else backend.bOpen B q

theorem srvEpochOpen_multi {cl : Cluster}
    (h : ¬ ∃ id, cl.leaderIds = GMap.listToSet [id]) (live : Bool) (γlv : GName)
    (B : backend.BNames) (q : Qp) :
    srvEpochOpen (GF := GF) live cl γlv B q = backend.bOpen B q := by
  simp [srvEpochOpen, h]

open Iris.ProofMode in
theorem srvEpochOpen_of_open (live : Bool) (cl : Cluster) (γlv : GName)
    (B : backend.BNames) (q : Qp) :
    backend.bOpen (GF := GF) B q ⊢ srvEpochOpen live cl γlv B q := by
  unfold srvEpochOpen
  split
  · split
    · iintro H; ileft; iexact H
    · exact .rfl
  · exact .rfl

open Iris.ProofMode in
/-- The lent share whole again, the live flag `true` for good. -/
theorem srvEpochLent_stop (γlv : GName) (B : backend.BNames) (q : Qp) :
    dghostVar (GF := GF) γlv DFrac.discard true ∗ srvEpochLent γlv B q ⊢ |={⊤}=> backend.bOpen B q := by
  letI : Fractional (backend.bOpen (GF := GF) B) := ⟨backend.bOpen_add B⟩
  haveI hT : ∀ a, Timeless (backend.bOpen (GF := GF) B a) := fun a => by
    unfold backend.bOpen; infer_instance
  iintro ⟨#Hlv, Hs⟩
  iunfold srvEpochLent at Hs
  icases Hs with ⟨%γ, %K, %hK, #Hs, Hr⟩
  haveI := hK
  imod epochSlots_close γlv γ iprop(backend.bOpen B (q.divide_even epochSlotN epochSlotN_pos) ∗ K) $$ [Hr] with Hall
  · iframe Hs Hr Hlv
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hall with ⟨Ho, -⟩
  imodintro
  iapply replicate_fractional_join (backend.bOpen (GF := GF) B) q epochSlotN epochSlotN_pos $$ Ho

open Iris.ProofMode in
/-- At the stop, the live flag `true` for good, the share is back. -/
theorem srvEpochOpen_stop (live : Bool) (cl : Cluster) (γlv : GName)
    (B : backend.BNames) (q : Qp) :
    dghostVar (GF := GF) γlv DFrac.discard true ∗ srvEpochOpen live cl γlv B q ⊢ |={⊤}=> backend.bOpen B q := by
  unfold srvEpochOpen
  split
  · split
    · iintro ⟨#Hlv, (Ho | Hs)⟩
      · imodintro; iexact Ho
      iapply srvEpochLent_stop γlv B q
      iframe Hlv Hs
    · iintro ⟨-, Ho⟩; imodintro; iexact Ho
  · iintro ⟨-, Ho⟩; imodintro; iexact Ho

/-- **`srvSnapRes` at the start mode and the applied index `ai`**: today's at `none` (`srvSnapResL_none`, `ai` unused);
at a lent start `srvSnapResM (some i)`'s rows at the current backend's inode `i`, the directory `J` of code's share of
the path exposed, and the ticket `L.Tk d.γB i J ai` at its names. -/
def srvSnapResL (lent : Option (SrvLent GF)) (s : Loc) (E : apply.AEnv GF) (γA : ApplyNames) (cl : Cluster)
    (ai : w64)
    -- (ledger "D1b item 1") the old generation's batch-lock family, at its stop channels
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ cl)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) : IProp GF :=
  match lent with
  -- (the start mode `none` keeps the lock's: `srvStopChans`, `srvSnapRes` have no held family)
  | none => srvSnapRes s E γA cl TMs
  | some L => iprop(∃ (i J : Fs.Ino) (d : mvcc.KBReal) (al : Loc) (dd : GoString),
      ⌜E.BkTie = srvBkTie d⌝ ∗
      srvStopChansM (some i) cl γA d TMs TMh ∗
      srvEpochOpen L.dfSlot.isSome cl E.γlv d.γB (srvOpenQ E.authMode) ∗
      srvAlarmStoreAddr s ↦□ al ∗
      srvCfgFieldAddr s go!"DataDir" ↦□ dd ∗ L.pathAt s E.γbe E.γlv d.γB dd J ∗
      L.offAt E.γbe ∗ backend.bFile d.γB (config.backendPathOf dd) ∗ L.Tk d.γB i J ai)

theorem srvSnapResL_none (s : Loc) (E : apply.AEnv GF) (γA : ApplyNames) (cl : Cluster) (ai : w64) :
    srvSnapResL (GF := GF) none s E γA cl ai = srvSnapRes s E γA cl := rfl

/-- **`srvSnapOwn` at the start mode** (`srvSnapOwnL_none`): the same rows, the backend's own resources at the mode; at
a lent start the read-only bundle at the mode's removal facts (`srvSnapROL L.Rm`, P17: the data store's directory),
with no server removal counter (the store's `γrm` counts). -/
def srvSnapOwnL (lent : Option (SrvLent GF)) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames)
    (ai : w64)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) : IProp GF :=
  match lent with
  | none => iprop(∃ (γm : GName) (c : Nat), srvSnapRO s ci E γr γm ∗ ⌜c ≤ uint.nat ai + 1⌝ ∗
      monoNatAuthOwn γm 1 c ∗ srvSnapResL none s E γA γr.raft.raft.cl ai TMs TMh)
  | some L => iprop(srvSnapROL L.Rm s ci E γr ∗ ⌜γr.kv.lm = .revocable → L.rowOk E.lpRow γr⌝ ∗
      srvSnapResL (some L) s E γA γr.raft.raft.cl ai TMs TMh)

theorem srvSnapOwnL_none (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames) (ai : w64) :
    srvSnapOwnL (GF := GF) none s ci E γr γA ai = srvSnapOwn s ci E γr γA ai := rfl

/-- The stop channels' rows at the lent mode's held family (`SrvLent.tmhOpt`) are the rows at the held family: the
mode `none` has none (ledger "Amendment D1 held family, layer 2"). -/
theorem srvSnapOwnL_tmhOpt (lent : Option (SrvLent GF)) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (γA : ApplyNames) (ai : w64) (TMs : TMFam GF) (TMh : ApplyNames → TMFam GF) :
    srvSnapOwnL (GF := GF) lent s ci E γr γA ai TMs (SrvLent.tmhOpt lent TMs TMh) =
      srvSnapOwnL lent s ci E γr γA ai TMs TMh := by
  cases lent <;> rfl

end snap

end EtcdGrove
end Perennial
