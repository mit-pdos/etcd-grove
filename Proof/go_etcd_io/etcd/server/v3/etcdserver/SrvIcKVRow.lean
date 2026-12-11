/- Lean-first (no Rocq counterpart).

**The server's commit certificate law, its store half, at the row keyed by request names** (d4 4d, 2026-12-11; the
text and proof of d6 step a3's `SrvIcLaw.lean`, branch `d6-a3/2026-12-08` 8a5ca25156, Frans Kaashoek's session,
copied, not merged, with the row keyed by `ρk`: d4 took over d6's step 4d by the user's decision, #92 7622677626).

At a commit point of a backend `bk` whose row is published (the server's `Ir := srvRow ρk …` in `metaTMR`, in the
batch lock's invariant `Pk`, which `obsInX` holds), the committed data `S`'s `Key` bucket is mvcc's image of a log
that is the KV model of a committed raft prefix at the row's read names, which agree with `ρk` (`rowNamesOk`: the
raft names equal, the KV names congruent; R1, B4-R), at a permitted compaction revision (`srvIcKVk`). With no step
and no later credit: the store's share is the row's quarter (`srvShareQ`), the store's state comes from `kvsN`
(`kvStoreInv`, timeless conjunct-wise: `persistent.law`), and mvcc's `mvccImage_commitE.law` runs at `kbIcLaw`'s mask
without `kvsN`. The inputs come back as they were.

Not the whole image (`bkImgAny`): `bkImg` reads `S`'s stored index, which lags the store between an entry's
`writes_done` and the next pre-commit save (d6 a3's finding); the rest of the image is the row's at a save point
(`rowImgAtSave.law`, `IcSave.lean`).

Untrusted and server-internal: none of these names is in an axiom's text.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRow

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-! ### The masks -/

/-- The store invariant's namespace is open at a commit point (`kbIcLaw`'s mask, at a backend opened on the file
`path`). -/
theorem kvsN_cmtMaskK (path : GoString) :
    (↑srvApi.kvsN : CoPset) ⊆ (⊤ \ ↑(backend.dbNs path)) \ ↑backend.cmtN := by
  intro p hp
  have hk : p ∈ (↑(nroot.@"server_kv_store") : CoPset) := hp
  rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
  refine ⟨⟨CoPset.mem_full, fun h' => ?_⟩, fun h' => ?_⟩
  · unfold backend.dbNs at h'
    exact ndot_ne_disjoint nroot (show ("server_kv_store" : String) ≠ "etcdBackendDb" by decide) p
      ⟨hk, nclose_subseteq _ _ p h'⟩
  · exact ndot_ne_disjoint nroot (show ("server_kv_store" : String) ≠ "backend" by decide) p
      ⟨hk, nclose_subseteq (nroot.@"backend") "cmt" p h'⟩

/-- mvcc's namespace is open at a commit point with the store invariant open. -/
theorem mvccN_cmtMaskK (path : GoString) :
    (↑mvcc.api.mvccN : CoPset) ⊆ ((⊤ \ ↑(backend.dbNs path)) \ ↑backend.cmtN) \ ↑srvApi.kvsN := by
  intro p hp
  have hm : p ∈ (↑(nroot.@"mvcc") : CoPset) := hp
  rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
  refine ⟨⟨⟨CoPset.mem_full, fun h' => ?_⟩, fun h' => ?_⟩, fun h' => ?_⟩
  · unfold backend.dbNs at h'
    exact ndot_ne_disjoint nroot (show ("mvcc" : String) ≠ "etcdBackendDb" by decide) p
      ⟨hm, nclose_subseteq _ _ p h'⟩
  · exact ndot_ne_disjoint nroot (show ("mvcc" : String) ≠ "backend" by decide) p
      ⟨hm, nclose_subseteq (nroot.@"backend") "cmt" p h'⟩
  · have h2 := srvApi.kvsN_mvccN p h'
    rw [Iris.Std.LawfulSet.mem_diff] at h2
    exact h2.2 hp

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- (d6 step a3; d4 4d R1) **The store half of the commit certificate of `S`**: at the published names `nm` (the late
slot `γw`), with read names `γr` agreeing with them and with the row's key `ρk` (`rowNamesOk`), `S`'s `Key` bucket is
mvcc's image of a log `L` that is the KV model of a committed raft prefix (`kvNx`), compacted at a permitted revision
`c` (`crevOk`). -/
def srvIcKVk (ρk : ReqNames) (γw : GName) (S : backend.Data) : IProp GF :=
  iprop(∃ (nm : SrvLate) (γr : ReadNames) (L : mvcc.Log) (c : Int) (u : Bool),
    latePub γw nm ∗ ⌜rowNamesOk ρk γr ∧ γr.kv = nm.γk ∧ γr.raft.pre = nm.pre ∧ γr.raft.ai0 = nm.ai0⌝ ∗
    srvApi.kvNx γr L ∗ srvApi.crevOk γr c ∗ □ mvcc.api.mvccImage S L c u)

/-- (d6 step a3, 13.10.4 steps 1, 3, 5-7, 9) **The store half of the server's certificate law, unary**: at a
backend `bk` (opened on the file `path`) whose row is published (the flag `γp bk` at `true`, the server's after
`srvRow_publish`), the batch lock's inputs at `S` with the server's row in `Pk` give `srvIcKV` of `S` by an update
at the commit point's mask, which gives the inputs back as they were. The row's quarter of the share is the
`mvccBackend` that `mvccImage_commitE.law` takes; the store's state is `kvsN`'s, every conjunct timeless; mvcc's
`mvccW` and the view are the inputs'. The pending row (the boot, restore and stop windows) is (2b)'s, not here. -/
theorem srvIcKVk_law (Hp : mvcc.api.persistent.law (GF := GF)) (Hc : mvcc.api.mvccImage_commitE.law (GF := GF))
    (cl : Cluster) (π : ApplyPhys) (γA' : ApplyNames) (ρk : ReqNames) (γw γl : GName)
    (γp : mvcc.KBReal → GName) (bk : mvcc.KBReal) (Q : w64 → IProp GF) (path : GoString)
    (hns : bk.γB.db.ns = backend.dbNs path) :
    dghostVar (GF := GF) (γp bk) DFrac.discard true ⊢
      □ ∀ (S : backend.Data) (X : backend.VData),
        backend.obsInX bk.γB bk.P (mvcc.api.mvccW bk.gx)
            (batchLockInv γA' (metaTMR cl π bk.γB bk.P (srvRow ρk γw γl γp bk) Q)) S X -∗
          |={(⊤ \ ↑bk.γB.db.ns) \ ↑backend.cmtN}=>
            backend.obsInX bk.γB bk.P (mvcc.api.mvccW bk.gx)
              (batchLockInv γA' (metaTMR cl π bk.γB bk.P (srvRow ρk γw γl γp bk) Q)) S X ∗
            □ srvIcKVk ρk γw S := by
  have hK := kvsN_cmtMaskK path
  have hM := mvccN_cmtMaskK path
  rw [← hns] at hK hM
  iintro #Ht !> %S %X Ho
  iunfold backend.obsInX at Ho
  icases Ho with ⟨HW, HPk, Hv, Hd, Hh, Hr, Hf⟩
  iunfold batchLockInv at HPk
  icases HPk with ⟨%mm, Hmt, HTM, Htok, Hreg, Hwd⟩
  iunfold metaTMR at HTM
  icases HTM with ⟨Hk, Hrow, HQ⟩
  ihave Hpub := srvRow_pending_excl ρk γw γl γp bk $$ [$Ht $Hrow]
  iunfold srvRowPub at Hpub
  icases Hpub with ⟨%nm, %kv, %γm, %γr, %on, %hγ, #Hlp, HrS, #Hi⟩
  iunfold srvImgIr at Hi
  icases Hi with ⟨%hnm, #Hkv, #Hsh⟩
  iunfold srvApi.kvStoreInv at Hkv
  icases Hkv with ⟨#Hm, #Hinv⟩
  iunfold srvShareQ at HrS
  icases HrS with ⟨%Pk'', HmB⟩
  haveI := Hp.1 kv γm
  haveI := fun σ => Hp.2.2.2.2.2.1 γm σ
  iinv Hinv with ⟨%σ, >Hs, >Hst, >Hcr, >Hsl, >Hnl, >#Hnx1, >#Hnx2, >#Hrc, >#Hco⟩ Hclose
  imod Hc _ kv γm σ (1 : Qp).half.half bk Pk'' S X hM $$ [$Hm $Hs $HmB $HW $Hv $Hd $Hf]
    with ⟨Hs, HmB, HW, Hv, Hd, Hf, %-, #-, %u, #Him⟩
  imod Hclose $$ [Hs Hst Hcr Hsl Hnl] with -
  · inext
    iexists σ
    iframe Hs Hst Hcr Hsl Hnl Hnx1 Hnx2 Hrc Hco
  imodintro
  isplitl [HW Hv Hd Hh Hr Hf Hmt Hk HQ HmB Htok Hreg Hwd]
  · iunfold backend.obsInX
    iframe HW Hv Hd Hh Hr Hf
    iunfold batchLockInv
    iexists mm
    iframe Hmt Htok Hreg Hwd
    iunfold metaTMR
    iframe Hk HQ
    iunfold srvRow
    iright
    iframe Ht
    iunfold srvRowPub
    iexists nm, kv, γm, γr, on
    iframe Hlp
    isplitr; · ipureintro; exact hγ
    isplitl [HmB]
    · iunfold srvShareQ
      iexists Pk''
      iexact HmB
    iintro !>
    iunfold srvImgIr
    iframe Hsh
    isplitr; · ipureintro; exact hnm
    iunfold srvApi.kvStoreInv
    iframe Hm Hinv
  iintro !>
  iunfold srvIcKVk
  iexists nm, γr, σ.log, σ.crev, u
  iframe Hlp Hnx1 Hco Him
  ipureintro
  exact ⟨hγ, hnm⟩

/-- (d6 step a3) **The store half as `kbIcLaw`** (`kbIcLaw_lift`): at any payload `KB`, the certificate of the
committed data alone. -/
theorem kbIcLaw_srvIcKVk (Hp : mvcc.api.persistent.law (GF := GF)) (Hc : mvcc.api.mvccImage_commitE.law (GF := GF))
    (cl : Cluster) (π : ApplyPhys) (γA' : ApplyNames) (ρk : ReqNames) (γw γl : GName)
    (γp : mvcc.KBReal → GName) (bk : mvcc.KBReal) (Q : w64 → IProp GF) (path : GoString)
    (hns : bk.γB.db.ns = backend.dbNs path) (KB : backend.Data → backend.Data → IProp GF) :
    dghostVar (GF := GF) (γp bk) DFrac.discard true ⊢
      backend.kbIcLaw bk.γB bk.P (mvcc.api.mvccW bk.gx)
        (batchLockInv γA' (metaTMR cl π bk.γB bk.P (srvRow ρk γw γl γp bk) Q)) KB
        (fun _ S => srvIcKVk ρk γw S) := by
  iintro #Ht
  iapply backend.kbIcLaw_lift
  iapply srvIcKVk_law Hp Hc cl π γA' ρk γw γl γp bk Q path hns $$ Ht

end defs

end EtcdGrove
end Perennial
