/- Lean-first (no Rocq counterpart). I-L, I-B. **The save transfer at the opener's real link** (T3-open point 3; ledger
2026-12-13, "the save transfer at the real link").

`hooksOk_server_futR` takes three premises beyond the server's hook resources; here they are produced at the opener's
`Pr := openSeedPr γr k0 π0` (`srvPr` at the lock's counter half `π0.ls`) and I-L's link `ilTLink γr k0 γl`:

* the certificate wand `lkCertW … (Pr γB) (Hc γB)` at every backend's names: `lkCertW_il` (the link's commit wand hands
  `srvPr` back with `ilCert` of the stored view at the stored index, `Hc := ilCert γr k0 n0`, `n0` the opened index);
* `hHs`: the save's certificate `Hc (rbData P S) m.1 ∨ applyRetired …` is `openSeedHk` at `S` (`srvHk` is `ilCert` at
  `metaIdxOf S = m.1`);
* `hHk`: the hook's last step (`hookLastStep`: nothing, or the `confState` put in `meta`) keeps the view (`meta` is no
  rest bucket, `hooksParams`) and the stored index (`confStateKey ≠ ciKey`), so `openSeedHk` carries over.

**Finding.** The hook certificate the real link certifies is `openSeedHk = srvHk ∨ applyRetired`, not `srvHk`: on the
retired arm (`ci_saveSpecC`: a retired generation's save certifies nothing of the stored view) `hHk` at `Hk := srvHk`
is false. A consumer needing `srvHk` (`registeredHk`, `generationHk`) must refute or discharge the retired arm on its
own evidence (codex-1's retirement design, #92 7666896074). Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenSeed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.SrvHk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. **The hooks' certificate at the opener's real link**: I-L's certificate of the data's view at its stored
index (`srvHk`, at the opened index `π0.m0.1`), or the backend's generation retired. -/
def openSeedHk (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams) (γB : BNames)
    (S : Data) : IProp GF :=
  iprop(srvHk γr k0 (uint.nat π0.m0.1) P S ∨ applyRetired (γA.withPh (futPhys π0 γB)))

instance openSeedHk_persistent (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams)
    (γB : BNames) (S : Data) : Persistent (openSeedHk (GF := GF) γr k0 γA π0 P γB S) := by
  unfold openSeedHk; infer_instance

/-- I-L. **The certificate wand at the opener's `Pr`, at every backend's names** (`lkCertW_il` at
`γA.withPh (futPhys π0 γB)`: its counter half is `π0.ls`, its opened index `π0.m0.1`). -/
theorem openSeed_lkCert (γA : ApplyNames) (π0 : ApplyPhys) (γr : ReadNames) (k0 : Nat) (γl : GName) :
    srvRaftLogInv (GF := GF) γr.raft ⊢
      □ ∀ γB : BNames, lkCertW (γA.withPh (futPhys π0 γB)) (ilTLink γr k0 γl) (openSeedPr γr k0 π0 γB)
        (ilCert γr k0 (uint.nat π0.m0.1)) := by
  iintro #Hinv !> %γB
  have heq : lkCertW (GF := GF) (γA.withPh (futPhys π0 γB)) (ilTLink γr k0 γl) (openSeedPr γr k0 π0 γB)
      (ilCert γr k0 (uint.nat π0.m0.1)) =
    lkCertW (γA.withPh (futPhys π0 γB)) (ilTLink γr k0 γl) (srvPr γr k0 (γA.withPh (futPhys π0 γB)).ph.ls)
      (ilCert γr k0 (uint.nat (γA.withPh (futPhys π0 γB)).ph.m0.1)) := rfl
  rw [heq]
  iapply lkCertW_il (γA.withPh (futPhys π0 γB)) γr k0 γl $$ Hinv

/-- I-L. **`hHs`**: the save's certificate at the data it stores is `openSeedHk`. -/
theorem openSeed_hHs (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams) (γB : BNames)
    (S : Data) (m : MetaCI) (hm : metaIs S m) :
    (iprop(□ (ilCert γr k0 (uint.nat π0.m0.1) (rbData P S) m.1 ∨ applyRetired (γA.withPh (futPhys π0 γB)))) :
      IProp GF) ⊢ □ openSeedHk γr k0 γA π0 P γB S := by
  have he : bkImage.metaIdxOf S = m.1 := by
    rw [← metaIdx_of_metaIs hm]; rfl
  iintro #H !>
  iunfold openSeedHk
  icases H with (#Hc | #Hr)
  · ileft; iunfold srvHk; rw [he]; iexact Hc
  · iright; iexact Hr

/-- I-L. **`hHk`**: the hook's last step (nothing, or `confState`'s put in `meta`) keeps `openSeedHk`: `meta` is not a
rest bucket (`hooksParams`), so the view is kept, and `confStateKey ≠ ciKey`, so the stored index is. -/
theorem openSeed_hHk (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams)
    (hH : storage.hooksParams P) (γB : BNames) (st1 st' : BSess) (hs : hookLastStep st1 st') :
    (iprop(□ openSeedHk γr k0 γA π0 P γB st1.S) : IProp GF) ⊢ □ openSeedHk γr k0 γA π0 P γB st'.S := by
  rcases hs with rfl | ⟨vb, rfl⟩
  · exact .rfl
  have hv : rbData P (st1.put mvcc.metaBI Perennial.EtcdGrove.schema.confStateKeyBytes vb false).S =
      rbData P st1.S := rbData_put_other st1 _ _ _ false hH.2.2.2.2
  have hi : bkImage.metaIdxOf
      (st1.put mvcc.metaBI Perennial.EtcdGrove.schema.confStateKeyBytes vb false).S =
      bkImage.metaIdxOf st1.S := by
    unfold bkImage.metaIdxOf
    simp only [BSess.put]
    rw [dget_put]
    have hk : Perennial.EtcdGrove.schema.confStateKeyBytes ≠ go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes := by decide
    simp [hk]
  unfold openSeedHk srvHk
  rw [hv, hi]

end defs

section hooks
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- I-B, I-L. **The hooks' contract at the opener's `Pr` and the real certificate** (`hooksOk_server_futR` at I-L's
link, with `openSeed_lkCert`, `openSeed_hHs`, `openSeed_hHk`): no interface hypothesis; the server's raft-log invariant
in place of the certificate wand. -/
theorem openSeed_hooksReal
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : BParams) (W : IProp GF) (bh lgh : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P) (γr : ReadNames) (k0 : Nat) (γl : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hQ : ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗ srvTermPos cl ∗
      inv applyN (consInv γA TRow.triv (ilTLink γr k0 γl)) ∗ srvRaftLogInv γr.raft ⊢
      hooksOk P (fun _ => W) (openSeedPk cl γA π0 P Ir Q) (storage.hooksIface bh)
        (openSeedPr γr k0 π0) (openSeedHk γr k0 γA π0 P) := by
  iintro ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #Hlog⟩
  ihave #Hlc := openSeed_lkCert γA π0 γr k0 γl $$ Hlog
  iapply (hooksOk_server_futR (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γA π0 ci P
    (fun _ => W) bh lgh hP hH (openSeedPr γr k0 π0) (fun _ => ilCert γr k0 (uint.nat π0.m0.1))
    (openSeedHk γr k0 γA π0 P) (openSeedHk γr k0 γA π0 P)
    (fun γB S m hm => openSeed_hHs γr k0 γA π0 P γB S m hm)
    (fun γB st1 st' hs => openSeed_hHk γr k0 γA π0 P hH γB st1 st' hs) (ilTLink γr k0 γl) Ir Q hQ)
  iframe H1 H2 H3 H4 H5 H6 H7 H8 Hlc

end hooks

end Perennial.EtcdGrove.etcd_dist.Skel
