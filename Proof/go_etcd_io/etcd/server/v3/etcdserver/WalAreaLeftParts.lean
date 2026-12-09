/- Lean-first (no Rocq counterpart).

# The WAL area's code pieces in a first start's three cases (hNS H7, plan §3 item 9; 2026-12-09)

`wal.bootResLeftKA a cfg` (ledger "hNS H7 (p)") gives code the WAL area `a`'s pieces in one of three forms:
fresh (`walAreaFreshAK a`), holding `Create`'s blank WAL (`walAreaBlankAK a`), or holding a blank WAL whose name may
not be durable (`walAreaUnnamedAK a`). `wal.Discard.spec` and `wal.Create.specSrv` take the fresh form's pieces
(`walAreaFreshAK`, the call permission on the area root whole): the blank forms hold it as two halves, on the area
root and on the WAL directory, the same key (`callKey` is the root a path is under: `walArea_callKey_dir`, from the
roots' well-formedness and the area root a root, facts the keep slot's row holds).
The blank WAL itself is the keep slot's row (`walNoSaveF0I`); code drops the facts its pieces carry about it.

Defs tier: lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeft
public import Proof.go_etcd_io.etcd.server.v3.storage.WalAreaFresh

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section parts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- A WAL directory of the area `r` is under `r`. -/
theorem isUnder_of_inArea {r dir nm : GoString} (h : WalFs.InArea r dir nm) : IsUnder r dir := by
  obtain ⟨-, rfl⟩ := h
  right
  exact ⟨nm, by rw [show go!"/" = [slashB] from rfl]⟩

/-- (hNS H7, plan §3 item 9) **A call on the WAL directory has the area root's key** (`callKey` is the root a path is
under, `Fs.callKey_eq`): the directory is under the root `a.r`, a root of `a.R`. -/
theorem walArea_callKey_dir (a : WalA GF) (hR : Fs.RootsOk a.R) (hr : (a.r, a.jr) ∈ a.R)
    (hin : WalFs.InArea a.r a.dir go!"wal") : Fs.callKey a.R a.dir = Fs.callKey a.R a.r := by
  rw [Fs.callKey_eq hR hr (isUnder_of_inArea hin), Fs.callKey_eq hR hr (Or.inl rfl)]

/-- (hNS H7, plan §3 item 9) **The blank WAL's area as the fresh area's pieces**: the two halves of the call
permission (on the root and on the WAL directory, one key) whole, the unlocked token; the blank WAL's facts dropped. -/
theorem walAreaBlankAK_freshAK (a : WalA GF) (dir : GoString)
    (hR : Fs.RootsOk a.R) (hr : (a.r, a.jr) ∈ a.R) :
    walAreaBlankAK a dir ⊢ walAreaFreshAK a dir := by
  unfold walAreaBlankAK walAreaFreshAK walFilesRK
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨%hp, ⟨Ho, Hd, Hp, Hr, Hc⟩, %id, %cid, %i, %d, -, Hu, Hc2, -, -⟩
  have hk := walArea_callKey_dir a hR hr hp.2.1
  isplitr
  · ipureintro; exact hp
  iframe Ho Hd Hp Hr Hu
  ihave Hc2 := Fs.osCallPerm_congr (L := hG.goose_localGS) _ hk $$ Hc2
  iapply (Fs.osCallPerm_halves (L := hG.goose_localGS) _ 1).2
  iframe Hc Hc2

/-- (hNS H7, plan §3 item 9) **The unnamed blank WAL's area as the fresh area's pieces** (as
`walAreaBlankAK_freshAK`). -/
theorem walAreaUnnamedAK_freshAK (a : WalA GF) (dir : GoString)
    (hR : Fs.RootsOk a.R) (hr : (a.r, a.jr) ∈ a.R) :
    walAreaUnnamedAK a dir ⊢ walAreaFreshAK a dir := by
  unfold walAreaUnnamedAK walAreaFreshAK
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨%hp, ⟨Ho, Hd, Hp, Hr, Hc⟩, %id, %cid, %i, %d, Hu, Hc2, -, -⟩
  have hk := walArea_callKey_dir a hR hr hp.2.1
  isplitr
  · ipureintro; exact hp
  iframe Ho Hd Hp Hr Hu
  ihave Hc2 := Fs.osCallPerm_congr (L := hG.goose_localGS) _ hk $$ Hc2
  iapply (Fs.osCallPerm_halves (L := hG.goose_localGS) _ 1).2
  iframe Hc Hc2

end parts

end EtcdGrove
end Perennial
