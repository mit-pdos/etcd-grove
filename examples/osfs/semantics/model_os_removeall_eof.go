//go:build linux

package semantics

import (
	"os"
	"strconv"
)

// os.RemoveAll's passes stop only after a pass whose last read reached the
// directory's end (trusted model; a draft for review, 2026-12-10, #85,
// pending Upamanyu's and Frans's approval).
//
// Decision: in removeAllFrom's model, after a pass's fd is closed, another
// pass follows exactly when the pass's last chunk did not reach the
// directory's end (DirReadNext's done), as Go's rule: Go makes one more pass
// exactly when the last chunk was full (respSize == reqSize), and
// Readdirnames(1024) returns fewer than 1024 names only at the end (or on an
// error, which the model returns as Go does). A chunk the model ends early
// (gomodel.Choose(), before done) stands for Go's full chunk of 1024 names,
// so a pass whose last chunk ended early is followed by another. Until
// 2026-12-10 another pass followed or not by a free gomodel.Choose(), so the
// passes could stop before any read reached the end, and RemoveAll of a
// quiescent non-empty directory could return the final unlinkat's ENOTEMPTY
// with no I/O error (the #85 lead's finding, bdA6: wal.Create's RemoveAll of
// a stale dir.tmp, wal.go:139, had an error arm no NoIoErr could exclude).
//
// What stays admitted (the F1 case of
// notes/axiom-review/fs-r2-pathfits.md, the reason the chunks are free): a
// name created by another thread during a pass is read, and removed, by a
// later pass before an old name a later chunk reads (a pass's first chunk
// ends early, the pass ends without reaching the end, the next pass's fresh
// read returns the new name first); a name created after the last pass's
// read reached the end is left, and the final unlinkat(AT_REMOVEDIR) fails
// with ENOTEMPTY (TestAtRemoveAllChunks, meta_at_calls_test.go: its xLeft
// case). The chunk loop is unchanged: another chunk through the same fd
// after any chunk but one that reached the end (Go: only after a full chunk
// whose removals all failed).
//
// Lean: models/os/model.go: modelRemoveAllFrom (the pass loop's `if end
// { break }`, translated: Code/os.lean, modelRemoveAllFrom.impl); Impl.lean:
// DirReadNext (the done branch: every name the directory had when the read
// began, still has, and that no operation touched since, was returned),
// Openat, Rmdirat. Proofs over it: Proof/os/RemoveAllRec.lean
// (rm_chunkEndPass, rm_chunkEndTail).
//
// Allowed: below, with nothing else running, RemoveAll returns nil and d is
// gone, whatever the directory sizes (a pass for each full chunk, chunks of
// 1024 in Go); with a concurrent creator, an error ENOTEMPTY with the new
// name left, or nil with it removed, in either order relative to old names.
// Excluded: RemoveAll stopping its passes before a read of d reached d's end
// (with no I/O error and no concurrent change, an ENOTEMPTY from the final
// rmdir of a directory whose names the passes never read).
//
// Why: documented (go1.27.3 src/os/removeall_at.go:150, `if respSize <
// reqSize { break }` after file.Close(); src/os/dir_unix.go:81-91, readdir's
// loop: it returns fewer than n names only when getdents returns 0 bytes, the
// end, or on an error) and, for the outcome, measured on C by
// TestRemoveAllEOFQuiescent (models_test.go: quiescent trees of 0, 1, 1023,
// 1024, 1025, 2048 and 3000 names, nested, each removed, RemoveAll nil):
// run-models-on-c.sh -run 'TestRemoveAllEOFQuiescent|TestAtRemoveAllChunks'.
// NOT YET MEASURED ON C (2026-12-10): run on Linux 7.3.5 (not C's 7.0) only;
// the run on C is the command above. etcd's wal.Create removes a stale
// dir.tmp with RemoveAll (wal.go:139), which with no I/O error and the
// directory its own must succeed.
func RemoveAllQuiescent(dir string) {
	os.MkdirAll(dir+"/d/e", 0o755)
	for i := 0; i < 3000; i++ { // three passes in Go: 1024, 1024, then 952 (< 1024: the end)
		f, _ := os.Create(dir + "/d/e/f" + strconv.Itoa(i))
		f.Close()
	}
	os.RemoveAll(dir + "/d")
	// allowed (no I/O error, nothing else running): nil with d gone
	// excluded: ENOTEMPTY from unlinkat(d/e, AT_REMOVEDIR) with names left in d/e
}
