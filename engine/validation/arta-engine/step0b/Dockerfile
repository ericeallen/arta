# check=skip=FromPlatformFlagConstDisallowed
# Build from an empty context. The sources a run checks enter only that run, never the image.

# con-agua for Linux: the x86-64 executable engine/kernel/check_link.py pins. The stage always runs as
# linux/amd64 (the constant platform the check above allows), so every host runs the same programs on
# the same inputs. Every input is pinned: the image by digest, its packages by snapshot.debian.org time and version, the
# source archive by SHA-256. Every intermediate file is named, since a name the compiler driver picks
# at random ends up in the executable. Debian's clang does not set up musl when targeting it (it would
# use glibc's startup files and headers), so the headers and the link inputs are named here. The
# `con-agua` target writes the executable, named `checker` as upstream's Makefile names it, and the
# statement of the musl linked into it.
FROM --platform=linux/amd64 debian:trixie-slim@sha256:ab3b3c8c5159eebfca4376430132d53c4d425f869c765ecbe47177a030da575d AS con-agua-build
SHELL ["/bin/bash", "-euo", "pipefail", "-c"]
RUN printf '%s\n' \
      'Types: deb' 'URIs: http://snapshot.debian.org/archive/debian/20261123T000000Z' \
      'Suites: trixie trixie-updates' 'Components: main' \
      'Signed-By: /usr/share/keyrings/debian-archive-keyring.pgp' 'Check-Valid-Until: no' '' \
      'Types: deb' 'URIs: http://snapshot.debian.org/archive/debian-security/20261123T000000Z' \
      'Suites: trixie-security' 'Components: main' \
      'Signed-By: /usr/share/keyrings/debian-archive-keyring.pgp' 'Check-Valid-Until: no' \
      > /etc/apt/sources.list.d/debian.sources; \
    apt-get update -qq; \
    apt-get install --no-install-recommends -y \
      clang-19=1:19.1.7-3+b1 lld-19=1:19.1.7-3+b1 musl-dev=1.2.5-3.1~deb13u1
ADD https://codeload.github.com/leanprover/con-agua/tar.gz/fa516c1d5fa4cddb01c9e8e2e56d88a1461864bb /con-agua.tar.gz
# The pinned revision's commit time.
ENV SOURCE_DATE_EPOCH=1795031983
WORKDIR /con-agua
# Upstream's flags, then its two smoke checks: the prelude is accepted, a malformed line exits 3.
RUN echo "2587f44d08828a94159a37f82d2e2e4bfa251126cda57e7259adaeeaf2f2508b  /con-agua.tar.gz" | sha256sum -c -; \
    tar -xzf /con-agua.tar.gz --strip-components=1; \
    musl=/usr/lib/x86_64-linux-musl; \
    clang-19 --target=x86_64-linux-musl -c checker.s -o checker.o; \
    clang-19 --target=x86_64-linux-musl -std=gnu23 -O2 -pthread -nostdinc \
      -isystem "$(clang-19 -print-resource-dir)/include" -isystem /usr/include/x86_64-linux-musl \
      -c main.c -o main.o; \
    ld.lld-19 -static -o checker "$musl/crt1.o" "$musl/crti.o" main.o checker.o "$musl/libc.a" "$musl/crtn.o"; \
    verdict=$(./checker vendor/con-leche/pins/leanprover-lean4-v4.35.0.prelude.ndjson); \
    test "$verdict" = accept; \
    printf 'not json\n' > malformed.ndjson; \
    status=0; ./checker malformed.ndjson > /dev/null || status=$?; \
    test "$status" = 3

FROM scratch AS con-agua
COPY --from=con-agua-build /con-agua/checker /checker
COPY --from=con-agua-build /usr/share/doc/musl-dev/copyright /musl-copyright

# The judge image.
FROM python:3.12-slim@sha256:2f17fc044b579bab302c2e8054d3a686e2cb9a83de48e70534b94cd8ebbe06a9
SHELL ["/bin/bash", "-euo", "pipefail", "-c"]
RUN arch=$(dpkg --print-architecture) && qemu=() && \
    if [[ $arch == arm64 ]]; then qemu=(qemu-user); fi && \
    apt-get update -qq && apt-get install --no-install-recommends -y \
      bubblewrap ca-certificates clang-19 curl git make time zstd "${qemu[@]}"

# The separate con-leche that implements --compare builds with its own pinned Lean.
RUN install_lean() { \
      local version=$1 x86_hash=$2 arm_hash=$3 arch suffix hash; \
      arch=$(dpkg --print-architecture); \
      case "$arch" in amd64) suffix=linux; hash=$x86_hash;; \
        arm64) suffix=linux_aarch64; hash=$arm_hash;; *) return 1;; esac; \
      curl -fLsS --retry 3 -o /tmp/lean.tar.zst \
        "https://github.com/leanprover/lean4/releases/download/v$version/lean-$version-$suffix.tar.zst"; \
      echo "$hash  /tmp/lean.tar.zst" | sha256sum -c -; \
      mkdir -p "/opt/lean-$version"; \
      tar --zstd -xf /tmp/lean.tar.zst --strip-components=1 -C "/opt/lean-$version"; \
      rm /tmp/lean.tar.zst; \
    }; \
    install_lean 4.36.0-rc1 26b3cea1a006ad419215520b8668dcd3f6a9eeba1a123756563a739f9c6274b2 \
      ed33fe9d78aca31e23b03159747b07b024c833c18e9d3fd1c01bd33f7aada731; \
    install_lean 4.35.0 7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d \
      c8f0f8a3920e839718b1343e6781fd80a3e9b1024fbcd7078eb30f54e806b028
ENV PATH="/opt/lean-4.36.0-rc1/bin:${PATH}" LEAN_NUM_THREADS=2

RUN mkdir /opt/con-leche && \
    curl -fLsS --retry 3 https://codeload.github.com/leanprover/con-leche/tar.gz/62ca1fd2dc083d446ba06c981b82ad0f469ff6bd \
      | tar -xz --strip-components=1 -C /opt/con-leche
# On arm64, judge.sh and build.sh run it under qemu-x86_64.
COPY --from=con-agua /checker /opt/con-agua/checker
RUN mkdir -p /run/user
WORKDIR /pilot
