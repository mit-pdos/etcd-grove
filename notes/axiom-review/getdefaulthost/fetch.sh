# Run examples/axiomcx/getdefaulthost on configuration C's kernel (Ubuntu 7.0.0-38-generic) in a QEMU
# machine without a network card. In a scratch copy of this directory:
#   (cd <repo>/examples && CGO_ENABLED=0 go test -c -o <copy>/t.test ./axiomcx/getdefaulthost/)
#   bash fetch.sh && bash mk.sh && bash run.sh out.txt
# fetch.sh downloads the kernel into x/, mk.sh packs initrd.gz (init.sh is its /init), run.sh boots it.
set -e
cd "$(dirname "$0")"; mkdir -p x
for p in linux-modules linux-image; do curl -sfLO https://launchpad.net/ubuntu/+archive/primary/+files/$p-7.0.0-38-generic_7.0.0-38.38_amd64.deb; done
ar p linux-modules-7.0.0-38-generic_7.0.0-38.38_amd64.deb data.tar | tar x -C x
ar p linux-image-7.0.0-38-generic_7.0.0-38.38_amd64.deb data.tar.zst | zstd -dc | tar x -C x
