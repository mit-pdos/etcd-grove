// Package etcdapi is a self-checking workload (scw) for bbolt over the network, restricted to the
// bbolt API etcd's backend uses, the way it uses it: a server that serves bbolt's transactions on a
// machine that may crash and restart at any step, and a checker, on a machine that never crashes,
// that runs requests against it from goroutines it forks without end, records their history, and
// panics unless the history is strictly serializable and every acknowledged commit durable. Its
// top-level theorem says no machine ever panics.
//
// The deployment has two machines, each running one function of this package on the same
// Deployment value:
//
//   - Server(d): real bbolt (the fork etc/goose.py's project bbolt pins) over the machine's files,
//     the database d.Dir/db opened with etcd's options, serving at d.Server (server.go);
//   - Check(d): the checker (check.go).
//
// The API, each with where etcd's server/storage/backend (at etc/goose.py's etcd pin) uses it:
//
//   - bolt.Open with etcd's options (MAP_POPULATE, NoFreelistSync, a 10 GiB initial mmap, the map
//     freelist; newBackend), and with NoSync as well for defragmentation's temporary database
//     (createDefragTmpDB); DB.Close (finishDefrag, backend.Close); DB.Sync (finishDefrag);
//   - DB.Begin(true), Tx.Commit (batchTx: begin, commit); DB.Begin(false), Tx.Rollback (readTx,
//     concurrentReadTx, snapshot.Close, defragdb); DB.View (Hash, hashBucketUpToKey);
//   - top-level buckets only: Tx.CreateBucketIfNotExists (UnsafeCreateBucket, defragdb),
//     Tx.DeleteBucket (UnsafeDeleteBucket), Tx.Bucket (every bucket access);
//   - Bucket.Put (unsafePut, defragdb), Bucket.Delete (UnsafeDelete), Bucket.Get
//     (schema.ReadStorageVersionFromSnapshot), Bucket.ForEach (unsafeForEach, Hash, defragdb),
//     Bucket.FillPercent (unsafePut's sequential puts, defragdb);
//   - Bucket.Cursor with Cursor.Seek and Cursor.Next (unsafeRange), Cursor.First and Cursor.Next
//     (hashBucketUpToKey); Tx.Cursor with Cursor.First and Cursor.Next, the root's buckets (Hash,
//     defragdb);
//   - Tx.WriteTo (Snapshot's WriteTo: Maintenance.Snapshot, a member's snapshot);
//   - one read-only transaction shared by concurrent goroutines (readTx, concurrentReadTx).
//
// etcd's backend also calls Tx.Size, Tx.Stats, Tx.DB, DB.Stats, DB.Info and DB.Path (sizes, metrics
// and logs), which change nothing the checker sees; the workload does not. It uses no other part of
// bbolt's API: no nested bucket, no CreateBucket, no DB.Update, no Tx.ForEach, no Cursor.Last,
// Cursor.Prev or Cursor.Delete, no Commit of a read-only transaction.
//
// The checker's requests: transactions of one round trip (Begin, operations, then Commit or
// Rollback, as etcd's batchTx and readTx; a View, as etcd's Hash; a read-only transaction whose
// operations run on concurrent goroutines, as etcd's shared readTx), interactive sessions (Begin,
// then operations, then the end, each a round trip, so that read transactions stay open while
// writers commit and the writer's lock is held across round trips), and defragmentations (etcd's
// blocking defrag). The operations (model.go): Get, Put, Delete, etcd's ranges (Seek, then Next) and
// its scans from the first key (First, then Next), a bucket's ForEach, the whole database read as
// etcd's Hash reads it (the root's cursor, then each bucket's ForEach) or through a snapshot
// (Tx.WriteTo into a file, opened by bolt.Open and read the same way), creating and deleting
// top-level buckets, on a few names, with values of random sizes up to several pages (overflow
// pages). It checks in rounds (Check): each round's history, from the database the previous
// round's audit read, by porcupine against bbolt's model.
package etcdapi

import "github.com/mit-pdos/etcd-grove/examples/lib/scw"

// Deployment is what every machine's program is given.
type Deployment struct {
	// Server is the server's address.
	Server string
	// Dir is the directory the server keeps its database in (the file Dir/db; defragmentation's
	// temporary database Dir/db.tmp and the snapshots' file Dir/snap), on its own machine.
	Dir string
}

// WellFormed says whether every program can run on d: the server's address is valid
// (scw.AddrOk), and the path of defragmentation's temporary database, d.Dir/db.tmp, is one Linux
// accepts by its length (pathFits). With a longer d.Dir, every defragmentation's bolt.Open of
// d.Dir/db.tmp fails with ENAMETOOLONG, so a defragmentation could never succeed (the server
// would answer each with an error), and the proof's invariant for defragmentation needs that path
// to fit. Every program returns at once on a d that is not well formed.
func WellFormed(d Deployment) bool {
	return scw.AddrOk(d.Server) && pathFits(d.Dir+"/db.tmp")
}

// pathFits says whether Linux accepts the path p by its length: shorter than PATH_MAX (4096
// bytes, the terminating NUL included) and no component longer than NAME_MAX (255 bytes): no run
// of 256 bytes without a '/'. Otherwise a path call on p fails with ENAMETOOLONG.
func pathFits(p string) bool {
	if len(p) >= 4096 {
		return false
	}
	run := 0
	for i := 0; i < len(p); i++ {
		if p[i] == '/' {
			run = 0
		} else {
			run++
			if run > 255 {
				return false
			}
		}
	}
	return true
}
