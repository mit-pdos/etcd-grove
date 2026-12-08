/-
Crash-aware specs of the `os`, `syscall` and `golang.org/x/sys/unix` calls minibolt makes on its
database file, over the generic crash invariant (`csInv N P R γ Good Ok`, `Proof/os/CrashSt.lean`:
the file at the path `P`, a name of a root directory of `R`, and half of the claim on that name):
the caller holds its part of the file (`csOwnF γ s`; with its half of the claim, `csOwn P R γ s`,
for the open, which also takes the tree's shared invariant and a share of the call permission of
`d`'s key) and shows `Ok` of each state the call passes through. Proved in `Proof/os/CrashStSpec.lean`.
Lean-first (no Rocq counterpart).

* `os.OpenFile.specCrashS`: `P = d/b`; absent or idle, to `csOpenSt` of it
  (created, its `create` logged, if absent); on failure maybe.
* `os.File.WriteAt.specCrashS`: idle, the write starting inside the file, to an idle state the
  loop reached (`WReach`: each attempt writes a prefix of the rest of the data, from the `nn` bytes
  a short write left written, `finBytes`), with the data written on success. The caller shows `Ok`
  of every state the loop may pass through: each `WReach` state idle, and with the next attempt in
  flight. The write misses the frozen bytes, and the mapped cells of its range are passed through
  (`mcellsAny`).
* `os.File.Truncate.specCrashS`: idle, growing: to grown (`csGrownOwn`: the new bytes zeros), or on
  failure maybe not (the `OsMeta` as the resize announced it); `Ok` of each `TReach` state, idle
  and with a truncate in flight.
* `syscall.Fdatasync.specCrashS` and `os.File.Sync.specCrashS`: idle `H ++ (F ++ T)` (`F` the
  frozen bytes, durable) to `csSynced` (every byte durable), which the caller shows `Ok`; on
  failure nothing changes.
* `golang_org.x.sys.unix.Mmap.specCrashS`/`Munmap.specCrashS`: the mappings change.
-/
module

public import Proof.os.PkgInit
public import Proof.os.CrashStOps
public import Spec.golang_org.x.sys.unix.Mmap
public import Spec.golang_org.x.sys.unix.Munmap

@[expose] public section

noncomputable section

namespace Perennial

open Fs

/-- The states a `WriteAt` of `data` at `off` reaches from `m`, `bs`, `nn` of the data's bytes
written: each attempt (of the rest of the data, from `off + nn`, its change number `n`) lands a
prefix of `k` bytes (`finBytes`, the bytes it reached past the old end with the candidates `zs`);
the next attempt starts from `nn + k`, or, after an errno (`EINTR`), from `nn` again. -/
inductive WReach (m : OsMeta) (bs : List ByteG) (off : Nat) (data : List w8) :
    Nat → OsMeta → List ByteG → Prop
  | refl : WReach m bs off data 0 m bs
  | step {nn : Nat} {m' : OsMeta} {bs' : List ByteG} (k nn' n : Nat) (zs : List Cands) :
      WReach m bs off data nn m' bs' → nn < data.length → k ≤ data.length - nn →
      (nn' = nn + k ∨ nn' = nn) → zs.length = pwSize m'.size (off + nn) k - m'.size → ZsOk m' zs →
      PwFresh m' bs' (off + nn) (data.drop nn) n →
      WReach m bs off data nn'
        (pwPostK true m' (off + nn) (data.drop nn) k n) (finBytes m' bs' (off + nn) (data.drop nn) k n zs)

/-- A state the loop reached has the start's cut (no attempt syncs). -/
theorem WReach.cut {m : OsMeta} {bs : List ByteG} {off : Nat} {data : List w8} {nn : Nat}
    {m' : OsMeta} {bs' : List ByteG} (h : WReach m bs off data nn m' bs') : m'.cut = m.cut := by
  induction h with
  | refl => rfl
  | step _ _ _ _ _ _ _ _ _ _ _ ih => simp [pwPostK, pwPost, OsMeta.announce, ih]

/-- A state the loop reached knows the page cache zero past the size at least as far as the start
(writes keep it, or raise it: `pwCz`). -/
theorem WReach.cz {m : OsMeta} {bs : List ByteG} {off : Nat} {data : List w8} {nn : Nat}
    {m' : OsMeta} {bs' : List ByteG} (h : WReach m bs off data nn m' bs') : m.cz ≤ m'.cz := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ _ _ _ _ _ _ _ _ _ _ ih => exact Nat.le_trans ih (le_pwCz _ _ _ _)

/-- A write that ends before the zeros known does not raise `cz`. -/
theorem pwCz_eq_of_lt {m : OsMeta} {z off n k : Nat} (hz : m.zf = some z) (h : off + n < z) :
    pwCz m off n k = m.cz := by
  unfold pwCz; rw [hz]; dsimp only; rw [if_neg (by omega)]

/-- A sync makes zeros known from at least the size. -/
theorem synced_zf_ge (m : OsMeta) : ∃ z, m.synced.zf = some z ∧ m.synced.size ≤ z :=
  ⟨_, rfl, by show m.size ≤ m.syncZ; unfold OsMeta.syncZ; have := le_pageEnd m.size; split <;> omega⟩

/-- What a state the loop reached knows of the zeros: the start's zeros, or raised to the write's
end; the page cache known zero as at the start or as one complete write of the data would leave
it (`pwCz`), and the latter once all of the data is written. -/
theorem WReach.czInv {m : OsMeta} {bs : List ByteG} {off : Nat} {data : List w8} {nn : Nat}
    {m' : OsMeta} {bs' : List ByteG} (h : WReach m bs off data nn m' bs') :
    (m'.zf = m.zf ∨ m'.zf = m.zf.map (fun z => max z (off + data.length))) ∧
    (m'.cz = m.cz ∨ m'.cz = pwCz m off data.length data.length) ∧
    (nn = data.length → m'.cz = pwCz m off data.length data.length) := by
  induction h with
  | refl =>
    refine ⟨.inl rfl, .inl rfl, fun h => ?_⟩
    unfold pwCz; split
    · rw [if_neg (by omega)]
    · rfl
  | @step nn0 m0 bs0 k nn' n zs _ hnn hk hn' _ _ _ ih =>
    obtain ⟨hz, hc, hd⟩ := ih
    have hl : (data.drop nn0).length = data.length - nn0 := List.length_drop
    have hzf : (pwPostK true m0 (off + nn0) (data.drop nn0) k n).zf =
        m0.zf.map (fun z => max z (off + data.length)) := by
      simp only [pwPostK, pwPost, OsMeta.announce]
      congr 1; funext z; rw [if_pos (by omega), show off + nn0 + (data.drop nn0).length =
        off + data.length by omega]
    have hcz : (pwPostK true m0 (off + nn0) (data.drop nn0) k n).cz =
        pwCz m0 (off + nn0) (data.drop nn0).length k := rfl
    rw [hzf, hcz]
    refine ⟨.inr ?_, ?_⟩
    · rcases hz with hz | hz <;> rw [hz] <;> cases m.zf <;> simp only [Option.map_none,
        Option.map_some, Option.some.injEq] <;> omega
    · have hL : 0 < data.length := by omega
      have hQ : ∀ z0, m0.zf = some z0 → pwCz m0 (off + nn0) (data.drop nn0).length k =
          if k = data.length - nn0 ∧ z0 ≤ off + data.length then
            max m0.cz (pageEnd (off + data.length)) else m0.cz := by
        intro z0 hz0; unfold pwCz; rw [hz0]; dsimp only
        rw [show off + nn0 + (data.drop nn0).length = off + data.length by omega, hl]
        split <;> split <;> first | rfl | (exfalso; omega)
      generalize hP : pwCz m off data.length data.length = P at hc hd ⊢
      cases hm : m.zf with
      | none =>
        rw [hm] at hz; simp only [Option.map_none] at hz
        have hm0 : m0.zf = none := by rcases hz with hz | hz <;> exact hz
        have hP' : P = m.cz := by rw [← hP]; unfold pwCz; rw [hm]
        have hQ' : pwCz m0 (off + nn0) (data.drop nn0).length k = m0.cz := by unfold pwCz; rw [hm0]
        rw [hQ']; omega
      | some z =>
        rw [hm] at hz; simp only [Option.map_some] at hz
        obtain ⟨z0, hz0, hzz⟩ : ∃ z0, m0.zf = some z0 ∧ (z0 ≤ off + data.length ↔
            z ≤ off + data.length) := by
          rcases hz with hz | hz
          · exact ⟨z, hz, Iff.rfl⟩
          · exact ⟨_, hz, by omega⟩
        have hP' : P = if z ≤ off + data.length then max m.cz (pageEnd (off + data.length))
            else m.cz := by
          rw [← hP]; unfold pwCz; rw [hm]; dsimp only
          split <;> split <;> first | rfl | (exfalso; omega)
        rw [hQ z0 hz0]
        by_cases h1 : z ≤ off + data.length <;>
          by_cases h2 : k = data.length - nn0 ∧ z0 ≤ off + data.length <;>
          (first | rw [if_pos h1] at hP' | rw [if_neg h1] at hP') <;>
          (first | rw [if_pos h2] | rw [if_neg h2]) <;> omega

/-- **The page cache known zero after a `WriteAt` that wrote all of its data**: as one complete
write of it leaves it (`pwCz`). -/
theorem WReach.cz_done {m : OsMeta} {bs : List ByteG} {off : Nat} {data : List w8}
    {m' : OsMeta} {bs' : List ByteG} (h : WReach m bs off data data.length m' bs') :
    m'.cz = pwCz m off data.length data.length :=
  h.czInv.2.2 rfl

/-- **A state the loop reached is one the write may pass through** (`WIn`), and the bytes written
so far are inside it. -/
theorem WReach.wIn {m : OsMeta} {bs : List ByteG} {off : Nat} {data : List w8} {nn : Nat}
    {m' : OsMeta} {bs' : List ByteG} (h : WReach m bs off data nn m' bs')
    (hl : bs.length = m.size) (hoff : off ≤ m.size) :
    WIn m bs off data m' bs' ∧ off + nn ≤ m'.size ∧ nn ≤ data.length := by
  induction h with
  | refl => exact ⟨wIn_refl off data hl, by simp; omega, Nat.zero_le _⟩
  | @step nn0 m0 bs0 k nn' n zs _ hnn hk hn' _ _ _ ih =>
    obtain ⟨hW, hS, -⟩ := ih
    have hne : data.drop nn0 ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hW' : WIn m bs off data (pwPost m0 (off + nn0) (data.drop nn0).length k)
        (finBytes m0 bs0 (off + nn0) (data.drop nn0) k n zs) :=
      wIn_fin hW hl (by omega) (by rw [List.length_drop]; omega)
        (by rw [show off + nn0 - off = nn0 by omega]) hne hS (by rw [List.length_drop]; exact hk)
    refine ⟨hW'.congr _ rfl rfl rfl rfl rfl, ?_, ?_⟩
    · show off + nn' ≤ pwSize m0.size (off + nn0) k
      unfold pwSize; split <;> omega
    · omega

/-- The states a growing `Truncate` to `sz` reaches from `m`, `bs`: unchanged, its `OsMeta` as an
attempt announced it (a failed attempt), or grown (the new bytes zeros, with the candidates `zs`
they had, then the zero an attempt numbered `n` announced). -/
inductive TReach (m : OsMeta) (bs : List ByteG) (sz : Nat) : OsMeta → List ByteG → Prop
  | refl : TReach m bs sz m bs
  | ann : TReach m bs sz (m.announce (min m.size sz) (rsHi true m.size sz) sz) bs
  | grown (n : Nat) (zs : List Cands) : zs.length = sz - m.size →
      TReach m bs sz (rsPost true m sz sz) (bs ++ zs.map (fun c0 => ((0 : w8), c0 ++ [(0, n)])))

namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

variable [os.Assumptions] in
/-- See the file header. -/
abbrev os.OpenFile.specCrashS : Prop :=
  ∀ (d b : GoString) (perm : w32) (N : Namespace) (R : Roots) (q : Qp) (γ : GName)
    (Good : Option OsFile → Prop) (Ok : CState → Prop) (s : CState),
  NameOk b → perm &&& W32 0o600 = W32 0o600 →
  (s = none ∨ ∃ i m bs fa fb, s = some (i, ⟨m, bs, fa, fb, .idle⟩)) → ↑osN ⊆ (⊤ : CoPset) \ ↑N →
  ↑osShN ⊆ (⊤ : CoPset) \ ↑N → (s = none → ∀ i, Ok (csNew i)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗ osCallPerm (GF := GF) (callKey R d) q ∗
      csInv (GF := GF) N (child d b) R γ Good Ok ∗ csOwn (GF := GF) (child d b) R γ s }}
    (App (App (App (Val (@! os.OpenFile)) (Val #(child d b))) (Val #(W64 0x42))) (Val #perm))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osCallPerm (callKey R d) q ∗
      ((∃ (fd : w64) (i : Ino), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧ (s = none ∨ sIno s = some i)⌝ ∗
          os.ownFile f fd (child d b) (DFrac.own 1) ∗ osFd fd (DFrac.own 1) ⟨i, true, true, none, none⟩ ∗
          csOwn (child d b) R γ (csOpenSt i s)) ∨
      (⌜err ≠ interface.nil ∧ f = null⌝ ∗ (csOwn (child d b) R γ s ∨
          ∃ i : Ino, csOwn (child d b) R γ (csOpenSt i s)))) }}

variable [os.Assumptions] in
/-- See the file header. -/
abbrev os.File.WriteAt.specCrashS : Prop :=
  ∀ (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice) (data : List w8)
    (dqs : DFrac) (off : w64) (dq : DFrac) (d : OsFd) (N : Namespace) (P : GoString) (R : Roots)
    (γ : GName) (Good : Option OsFile → Prop) (Ok : CState → Prop) (m : OsMeta)
    (bs : List ByteG) (fa fb : Nat),
  d.writable = true → 0 ≤ off.toInt → off.toNat ≤ m.size → off.toNat + data.length < 2 ^ 63 →
  0 < data.length → data.length ≤ 0x40000000 →
  ↑osN ⊆ (⊤ : CoPset) \ ↑N → (off.toNat + data.length ≤ fa ∨ fb ≤ off.toNat) →
  (∀ nn m' bs', WReach m bs off.toNat data nn m' bs' →
    Ok (some (d.ino, ⟨m', bs', fa, fb, .idle⟩)) ∧ (nn < data.length → ∀ t n,
      PwFresh m' bs' (off.toNat + nn) (data.drop nn) n →
      Ok (some (d.ino, ⟨m', bs', fa, fb, .write t (off.toNat + nn) (data.drop nn) n⟩)))) →
  {{ osInv (GF := GF) ∗ csInv (GF := GF) N P R γ Good Ok ∗ os.ownFile (GF := GF) f fd name dqf ∗
      sl ↦*{dqs} data ∗ osFd (GF := GF) fd dq d ∗
      csOwnF (GF := GF) γ (some (d.ino, ⟨m, bs, fa, fb, .idle⟩)) ∗
      mcellsAny (GF := GF) m.maps off.toNat (off.toNat + data.length) }}
    (App (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"WriteAt")) (Val #sl))
      (Val #off))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      os.ownFile f fd name dqf ∗ sl ↦*{dqs} data ∗ osFd fd dq d ∗
      mcellsAny m.maps off.toNat (off.toNat + data.length) ∗
      ∃ (nn : Nat) (m' : OsMeta) (bs' : List ByteG),
        ⌜WReach m bs off.toNat data nn m' bs' ∧
          ((n = W64 data.length ∧ err = interface.nil ∧ nn = data.length ∧
              off.toNat + data.length ≤ m'.size ∧
              ∀ i < data.length, (bs'[off.toNat + i]?).map Prod.fst = data[i]?) ∨
           (n = W64 0 ∧ err ≠ interface.nil))⌝ ∗
        csOwnF γ (some (d.ino, ⟨m', bs', fa, fb, .idle⟩)) }}

variable [os.Assumptions] in
/-- See the file header. -/
abbrev os.File.Truncate.specCrashS : Prop :=
  ∀ (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sz : w64) (dq : DFrac) (d : OsFd)
    (N : Namespace) (P : GoString) (R : Roots) (γ : GName) (Good : Option OsFile → Prop)
    (Ok : CState → Prop) (m : OsMeta) (bs : List ByteG) (fa fb : Nat),
  0 ≤ fd.toInt → d.writable = true → 0 ≤ sz.toInt → m.size ≤ sz.toNat →
  ↑osN ⊆ (⊤ : CoPset) \ ↑N →
  (∀ m' bs', TReach m bs sz.toNat m' bs' →
    Ok (some (d.ino, ⟨m', bs', fa, fb, .idle⟩)) ∧
      ∀ t n, Ok (some (d.ino, ⟨m', bs', fa, fb, .trunc t sz.toNat n⟩))) →
  {{ osInv (GF := GF) ∗ csInv (GF := GF) N P R γ Good Ok ∗ os.ownFile (GF := GF) f fd name dqf ∗
      osFd (GF := GF) fd dq d ∗ csOwnF (GF := GF) γ (some (d.ino, ⟨m, bs, fa, fb, .idle⟩)) ∗
      mcellsAny (GF := GF) m.maps m.size (rsHi true m.size sz.toNat) }}
    (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Truncate")) (Val #sz))
  {{ (err : GoInterface), RET #err; os.ownFile f fd name dqf ∗ osFd fd dq d ∗
      ((⌜err = interface.nil⌝ ∗ ∃ n m0, ⌜m0 = m ∨ m0 = m.announce (min m.size sz.toNat) (rsHi true m.size sz.toNat) sz.toNat⌝ ∗
          csGrownOwn d.ino γ m0 bs fa fb sz.toNat n) ∨
       (⌜err ≠ interface.nil⌝ ∗
         ((∃ n m0, ⌜m0 = m ∨ m0 = m.announce (min m.size sz.toNat) (rsHi true m.size sz.toNat) sz.toNat⌝ ∗
          csGrownOwn d.ino γ m0 bs fa fb sz.toNat n) ∨
          (csOwnF γ (some (d.ino, ⟨m.announce (min m.size sz.toNat) (rsHi true m.size sz.toNat) sz.toNat,
              bs, fa, fb, .idle⟩)) ∗
            mcellsAny m.maps m.size (rsHi true m.size sz.toNat))))) }}

variable [os.Assumptions] in
/-- See the file header. -/
abbrev os.File.Sync.specCrashS : Prop :=
  ∀ (f : Loc) (fd : w64) (name : GoString) (dqf dq : DFrac) (d : OsFd) (N : Namespace)
    (P : GoString) (R : Roots) (γ : GName) (Good : Option OsFile → Prop) (Ok : CState → Prop)
    (m : OsMeta) (H F T : List ByteG) (fa fb : Nat),
  H.length = fa → fa + F.length = fb → (∀ y ∈ F, y = durB y.1) →
  ↑osN ⊆ (⊤ : CoPset) \ ↑N → Ok (some (d.ino, csSynced m H F T fa fb)) →
  {{ osInv (GF := GF) ∗ csInv (GF := GF) N P R γ Good Ok ∗ os.ownFile (GF := GF) f fd name dqf ∗
      osFd (GF := GF) fd dq d ∗
      csOwnF (GF := GF) γ (some (d.ino, ⟨m, H ++ (F ++ T), fa, fb, .idle⟩)) }}
    (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Sync")) (Val #()))
  {{ (err : GoInterface), RET #err; os.ownFile f fd name dqf ∗ osFd fd dq d ∗
      ((⌜err = interface.nil⌝ ∗ csOwnF γ (some (d.ino, csSynced m H F T fa fb))) ∨
       (⌜err ≠ interface.nil⌝ ∗
         csOwnF γ (some (d.ino, ⟨m, H ++ (F ++ T), fa, fb, .idle⟩)))) }}

variable [syscall.Assumptions] in
/-- See the file header. -/
abbrev syscall.Fdatasync.specCrashS : Prop :=
  ∀ (fd : w64) (dq : DFrac) (d : OsFd) (N : Namespace) (P : GoString) (R : Roots) (γ : GName)
    (Good : Option OsFile → Prop) (Ok : CState → Prop) (m : OsMeta) (H F T : List ByteG)
    (fa fb : Nat),
  H.length = fa → fa + F.length = fb → (∀ y ∈ F, y = durB y.1) →
  ↑osN ⊆ (⊤ : CoPset) \ ↑N → Ok (some (d.ino, csSynced m H F T fa fb)) →
  {{ osInv (GF := GF) ∗ csInv (GF := GF) N P R γ Good Ok ∗ osFd (GF := GF) fd dq d ∗
      csOwnF (GF := GF) γ (some (d.ino, ⟨m, H ++ (F ++ T), fa, fb, .idle⟩)) }}
    (App (Val (@! syscall.Fdatasync)) (Val #fd))
  {{ (e : w64), RET #(errnoErr e); osFd fd dq d ∗
      ((⌜e = 0⌝ ∗ csOwnF γ (some (d.ino, csSynced m H F T fa fb))) ∨
       (⌜e ≠ 0⌝ ∗
         csOwnF γ (some (d.ino, ⟨m, H ++ (F ++ T), fa, fb, .idle⟩)))) }}

variable [golang_org.x.sys.unix.Assumptions] in
/-- See the file header. -/
abbrev golang_org.x.sys.unix.Mmap.specCrashS : Prop :=
  ∀ (fd off len prot fl : w64) (dq : DFrac) (d : OsFd) (N : Namespace) (P : GoString) (R : Roots)
    (γ : GName) (Good : Option OsFile → Prop) (Ok : CState → Prop) (m : OsMeta)
    (bs : List ByteG) (fa fb : Nat),
  d.readable = true → off = 0 → 0 < len.toInt → prot.toNat = PROT_READ →
  (fl.toNat = MAP_SHARED ∨ fl.toNat = MAP_SHARED + MAP_POPULATE) → ↑osN ⊆ (⊤ : CoPset) \ ↑N →
  (∀ base : Loc,
    Ok (some (d.ino, ⟨{ m with maps := <[base := len.toNat]> m.maps }, bs, fa, fb, .idle⟩))) →
  {{ osInv (GF := GF) ∗ csInv (GF := GF) N P R γ Good Ok ∗ osFd (GF := GF) fd dq d ∗
      csOwnF (GF := GF) γ (some (d.ino, ⟨m, bs, fa, fb, .idle⟩)) }}
    (App (App (App (App (App (Val (@! golang_org.x.sys.unix.Mmap)) (Val #fd)) (Val #off))
      (Val #len)) (Val #prot)) (Val #fl))
  {{ (sl : GoSlice) (e : w64), RET (PairV #sl #(errnoErr e)); osFd fd dq d ∗
      ((∃ base : Loc, ⌜e = 0 ∧ sl = ⟨base, len, len⟩⌝ ∗
          csOwnF γ
            (some (d.ino, ⟨{ m with maps := <[base := len.toNat]> m.maps }, bs, fa, fb, .idle⟩)) ∗
          ∃ bs0 : List w8, ⌜bs0.length = m.size⌝ ∗
            cellsR base 0 len.toNat (fun i => toCellVal bs0[i]?)) ∨
       (⌜e ≠ 0 ∧ sl = slice.nil⌝ ∗ csOwnF γ (some (d.ino, ⟨m, bs, fa, fb, .idle⟩)))) }}

variable [golang_org.x.sys.unix.Assumptions] in
/-- See the file header. -/
abbrev golang_org.x.sys.unix.Munmap.specCrashS : Prop :=
  ∀ (base : Loc) (len : w64) (i : Ino) (N : Namespace) (P : GoString) (R : Roots) (γ : GName)
    (Good : Option OsFile → Prop) (Ok : CState → Prop) (m : OsMeta) (bs : List ByteG)
    (fa fb : Nat) (vf : Nat → val),
  0 < len.toInt → m.maps !! base = some len.toNat → ↑osN ⊆ (⊤ : CoPset) \ ↑N →
  Ok (some (i, ⟨{ m with maps := GMap.delete base m.maps }, bs, fa, fb, .idle⟩)) →
  {{ osInv (GF := GF) ∗ csInv (GF := GF) N P R γ Good Ok ∗
      csOwnF (GF := GF) γ (some (i, ⟨m, bs, fa, fb, .idle⟩)) ∗ cellsR (GF := GF) base 0 len.toNat vf }}
    (App (Val (@! golang_org.x.sys.unix.Munmap)) (Val #(⟨base, len, len⟩ : GoSlice)))
  {{ (e : w64), RET #(errnoErr e);
      (⌜e = 0⌝ ∗ csOwnF γ (some (i, ⟨{ m with maps := GMap.delete base m.maps }, bs, fa, fb, .idle⟩))) ∨
      (⌜e ≠ 0⌝ ∗
        (csOwnF γ (some (i, ⟨{ m with maps := GMap.delete base m.maps }, bs, fa, fb, .idle⟩)) ∨
         (csOwnF γ (some (i, ⟨m, bs, fa, fb, .idle⟩)) ∗ cellsR base 0 len.toNat vf))) }}

end spec

end EtcdGrove
end Perennial
