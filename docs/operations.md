<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Operations, Data Integrity, Backups, and Offsite Mirroring (`A35`)

## Data & Artifact Durability
- **Canonical primary source:** Git repository `yang-baxter-equational-frontier` (branch `main`, immutable tag `v1.0.0`).
- **Frozen release deliverables (`dist/`):** `Donahue_2026_yang_baxter_equational_frontier.pdf` and `arxiv_submission.tar.gz`, checksummed in `MANIFEST.sha256` and timestamped via DigiCert RFC 3161 TSA (`MANIFEST.sha256.tsr`) and Bitcoin OpenTimestamps (`MANIFEST.sha256.ots`).
- **Data provenance (`data/`):** All witness banks and the canonical $144\times 144$ manifest carry SHA-256 digests in `data/MANIFEST.sha256`.

## Backup & Offsite Mirror Procedure
1. **Local cold bundle backup:** Create a self-contained portable Git bundle with full history and tags:
   ```bash
   git bundle create ../yang-baxter-equational-frontier-v1.0.0.bundle --all
   git bundle verify ../yang-baxter-equational-frontier-v1.0.0.bundle
   ```
2. **Primary remote & offsite archival mirrors:**
   - GitHub primary origin: `https://github.com/0thernes/yang-baxter-equational-frontier`
   - Software Heritage permanent archive: submit repository URL to `https://archive.softwareheritage.org/save/` after pushing tag `v1.0.0`.
   - Master research archive mirror: register frozen PDF, pinned commit SHA, SHA-256 digest, and SWHID in `https://github.com/0thernes/0thernes-research-archive` after GitHub Release `v1.0.0` is live.
3. **Recovery verification:** Clone from the offline bundle or remote mirror and execute `REPLICATION.md` (`sha256sum -c MANIFEST.sha256` + `just verify`).
