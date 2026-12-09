/- Lean-first (no Rocq counterpart).

# The WAL area's code pieces in a first start's three cases (hNS H7, plan §3 item 9; 2026-12-09)

`wal.bootResLeftKA a cfg` (ledger "hNS H7 (p)") gives code the WAL area `a`'s pieces in one of three forms:
fresh (`walAreaFreshAK a`), holding `Create`'s blank WAL (`walAreaBlankAK a`), or holding a blank WAL whose name may
not be durable (`walAreaUnnamedAK a`). `wal.Discard.spec` and `wal.Create.specSrv` take the fresh form's pieces
(`walAreaFreshAK`, the call permission on the area root whole): the blank forms hold it as two halves, on the area
root and on the WAL directory, the same key (`callKey a.R a.dir = callKey a.R a.r`, the directory under the root).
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

/-- (hNS H7, plan §3 item 9) **The blank WAL's area as the fresh area's pieces**: the two halves of the call
permission (on the root and on the WAL directory, one key) whole, the unlocked token; the blank WAL's facts dropped. -/
theorem walAreaBlankAK_freshAK (a : WalA GF) (dir : GoString)
    (hk : (letI := a.ext; letI := a.semOk; letI := a.has; Fs.callKey a.R a.dir) =
      (letI := a.ext; letI := a.semOk; letI := a.has; Fs.callKey a.R a.r)) :
    walAreaBlankAK a dir ⊢ walAreaFreshAK a dir := by
  unfold walAreaBlankAK walAreaFreshAK walFilesRK
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨%hp, ⟨Ho, Hd, Hp, Hr, Hc⟩, %id, %cid, %i, %d, -, Hu, Hc2, -, -⟩
  isplitr
  · ipureintro; exact hp
  iframe Ho Hd Hp Hr Hu
  ihave Hc2 := Fs.osCallPerm_congr (L := hG.goose_localGS) _ hk $$ Hc2
  iapply (Fs.osCallPerm_halves (L := hG.goose_localGS) _ 1).2
  iframe Hc Hc2

/-- (hNS H7, plan §3 item 9) **The unnamed blank WAL's area as the fresh area's pieces** (as
`walAreaBlankAK_freshAK`). -/
theorem walAreaUnnamedAK_freshAK (a : WalA GF) (dir : GoString)
    (hk : (letI := a.ext; letI := a.semOk; letI := a.has; Fs.callKey a.R a.dir) =
      (letI := a.ext; letI := a.semOk; letI := a.has; Fs.callKey a.R a.r)) :
    walAreaUnnamedAK a dir ⊢ walAreaFreshAK a dir := by
  unfold walAreaUnnamedAK walAreaFreshAK
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨%hp, ⟨Ho, Hd, Hp, Hr, Hc⟩, %id, %cid, %i, %d, Hu, Hc2, -, -⟩
  isplitr
  · ipureintro; exact hp
  iframe Ho Hd Hp Hr Hu
  ihave Hc2 := Fs.osCallPerm_congr (L := hG.goose_localGS) _ hk $$ Hc2
  iapply (Fs.osCallPerm_halves (L := hG.goose_localGS) _ 1).2
  iframe Hc Hc2

end parts

end EtcdGrove
end Perennial
