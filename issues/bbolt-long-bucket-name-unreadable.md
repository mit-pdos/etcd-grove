---
upstream: fixed
checked: 2026-12-18
links:
  - etcd-io/bbolt#1367 issue open: CreateBucket accepts names longer than MaxKeySize, reported as a documentation mismatch that "does not corrupt the database"; open to track the backports
  - etcd-io/bbolt#1400 pr merged: the fix on main (CreateBucket and CreateBucketIfNotExists return ErrKeyTooLarge above MaxKeySize), which also excludes this panic
  - etcd-io/bbolt#1368 pr closed: an earlier attempt at the same fix
blocks-proof: no
---

# bbolt: `CreateBucket` commits a bucket with a 2 GiB name that every later lookup panics on

`Tx.CreateBucket` accepts a bucket name of any non-zero length. With a name of 2147483600 bytes, or
two names of 1073741800 bytes created in one transaction, `CreateBucket` and `Commit` succeed, and
every later lookup of a bucket stored in that page (`Tx.Bucket`) panics with `slice bounds out of
range [::2147483648] with length 2147483647`. The database cannot be read through that page again.

**Expected:** `CreateBucket` should return an error for a name bbolt cannot store, as its
[Go doc](https://github.com/etcd-io/bbolt/blob/e7a8b2dd498494a3766ba24dd94d3509e5588485/tx.go#L114-L116)
says ("Returns an error ... if the bucket name is too long") and as `Put` does for a key longer
than `MaxKeySize` (`ErrKeyTooLarge`).

**Impact:** applications that take bucket names from their input and let them reach about 1 GiB,
on 64-bit platforms (on 32-bit platforms the bound is 256 MB). The committed bucket cannot be read
back, nor can its neighbours on the same page. Not etcd, whose bucket names are a few bytes. Present
in v1.5.0 (and unchanged in v1.5.1); fixed on `main` by #1400, not yet in a release.

**Reproduction:** `TestLongBucketName` in
[`issues/bbolt-long-bucket-name-unreadable/long_bucket_name_test.go`](bbolt-long-bucket-name-unreadable/long_bucket_name_test.go),
a module of its own whose `go.mod` requires etcd-io/bbolt v1.5.0
(e7a8b2dd498494a3766ba24dd94d3509e5588485, 2026-06-03, the version etcd's `go.mod` uses), go1.27.3
linux/amd64, one subtest at a time (a few GB of memory and of `/dev/shm` each):

```
$ go test . -run 'TestLongBucketName/^one$' -count=1 -v
=== RUN   TestLongBucketName/one
    long_bucket_name_test.go:74: 1 bucket name(s) of 2147483600 bytes were created and committed, but looking one up failed: panic: runtime error: slice bounds out of range [::2147483648] with length 2147483647
        	go.etcd.io/bbolt/internal/common.UnsafeByteSlice (unsafe.go:26)
        	go.etcd.io/bbolt/internal/common.(*leafPageElement).Value (page.go:320)
        	go.etcd.io/bbolt.(*Cursor).keyValue (cursor.go:386)
        	go.etcd.io/bbolt.(*Cursor).seek (cursor.go:165)
        	go.etcd.io/bbolt.(*Bucket).Bucket (bucket.go:97)
        	go.etcd.io/bbolt.(*Tx).Bucket (tx.go:112)
--- FAIL: TestLongBucketName/one (9.36s)
$ go test . -run 'TestLongBucketName/^two$' -count=1 -v
=== RUN   TestLongBucketName/two
    long_bucket_name_test.go:74: 2 bucket name(s) of 1073741800 bytes were created and committed, but looking one up failed: panic: runtime error: slice bounds out of range [::2147483648] with length 2147483647
        	go.etcd.io/bbolt/internal/common.UnsafeByteSlice (unsafe.go:26)
        	go.etcd.io/bbolt/internal/common.(*leafPageElement).Key (page.go:313)
        	go.etcd.io/bbolt.(*Cursor).nsearch.func2 (cursor.go:364)
        	go.etcd.io/bbolt.(*Cursor).nsearch (cursor.go:363)
        	go.etcd.io/bbolt.(*Cursor).search (cursor.go:293)
        	go.etcd.io/bbolt.(*Cursor).seek (cursor.go:162)
        	go.etcd.io/bbolt.(*Bucket).Bucket (bucket.go:97)
--- FAIL: TestLongBucketName/two (9.34s)
FAIL	boltlongname	10.080s
```

**Cause:** [`CreateBucket`](https://github.com/etcd-io/bbolt/blob/e7a8b2dd498494a3766ba24dd94d3509e5588485/bucket.go#L159-L165)
and [`CreateBucketIfNotExists`](https://github.com/etcd-io/bbolt/blob/e7a8b2dd498494a3766ba24dd94d3509e5588485/bucket.go#L217-L223)
check only that the name is not empty, where
[`Put`](https://github.com/etcd-io/bbolt/blob/e7a8b2dd498494a3766ba24dd94d3509e5588485/bucket.go#L465-L470)
checks the key against `MaxKeySize`. A bucket is stored as a leaf entry (its name and a 32-byte
header), and the readers [`leafPageElement.Key` and `Value`](https://github.com/etcd-io/bbolt/blob/e7a8b2dd498494a3766ba24dd94d3509e5588485/internal/common/page.go#L310-L321)
slice it out of a [`[MaxAllocSize]byte` array](https://github.com/etcd-io/bbolt/blob/e7a8b2dd498494a3766ba24dd94d3509e5588485/internal/common/unsafe.go#L26)
based at the element header (2 GiB − 1 on 64-bit platforms), so an entry ending 2 GiB or more past
its header is written by `Commit` but cannot be read. The same window limits `Put`'s values
(`bbolt-max-value-size-unusable`), but there `MaxKeySize` and `MaxValueSize` at least bound each part.

## Proof

no: bbolt's API spec of `Tx.CreateBucket`/`Tx.CreateBucketIfNotExists` takes the premise that the
name is at most `MaxKeySize` bytes (D12, `notes/bbolt-spec-decisions.md`), which etcd's bucket names
meet; and the goosed fork (`upamanyus/bbolt` `8ca0aa7c`, `etc/goose.py`'s project bbolt) passes both
subtests (`go test -modfile=go.fork.mod`), its `UnsafeByteSlice` being built with `unsafe.Slice`
instead of a `[MaxAllocSize]byte` array.

## Fix

Upstream #1400 (merged on `main` 2026-12-16, b88ce01c3074a4c6c4293e243f5624f255e3ade5) makes both
functions return `ErrKeyTooLarge` for a name longer than `MaxKeySize`, which excludes these names;
#1367 tracks its backport to v1.3, v1.4 and v1.5. No fix branch of ours.

## Notes

#1367 and #1400 treat the missing check as documentation only ("This does not corrupt the
database"); this file is the bad outcome it allows, which would support the backport. By code
reading only (untested): a name of 2^32 bytes or more would also wrap the `uint32` `pos` and
`ksize` fields [`WriteInodeToPage`](https://github.com/etcd-io/bbolt/blob/e7a8b2dd498494a3766ba24dd94d3509e5588485/internal/common/inode.go#L86-L95)
stores. The documentation finding (names just above `MaxKeySize` accepted, no panic) is
[`nonissues/bbolt-bucket-name-length-unchecked.md`](../nonissues/bbolt-bucket-name-length-unchecked.md);
the same 2 GiB window for values is [`bbolt-max-value-size-unusable`](bbolt-max-value-size-unusable.md).
