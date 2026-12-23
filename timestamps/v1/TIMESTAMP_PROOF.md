# Cryptographic Timestamp Proof — paper_shear_flows_beyond_energy_limit (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_shear_flows_beyond_energy_limit (v1)`
- **Proof Package Generated:** `2026-12-23 00:44:35 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `56cf1294a00da99ca6b0bbd7b50a9fd80f8ad80fbad689d0460254c8638bf23a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 00:44:29 UTC** (signed by DigiCert, serial `0xCC2EDF587A249D7A665E4CA760041885`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 00:44 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `shear_flows_beyond_energy_limit_v1.pdf` | 814,277 | `daff718a5c4029b8613d82e4208d728381cb375dd70b4ace356358a3b68f1cb7` |
| `shear_flows_beyond_energy_limit.tex` | 134,340 | `eafb121cdc9973127e2e14e77323161623f25f2b501a2c86aa6bc71ed3c84a02` |
| `shear_flows_beyond_energy_limit_v1_source.zip` | 76,914 | `ce3d5034f63e118a45a6140ac7e6715a0f907758fb041dfbf3cb460d3268a68b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `56cf1294a00da99ca6b0bbd7b50a9fd80f8ad80fbad689d0460254c8638bf23a`) at **`2026-12-23 00:44:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `shear_flows_beyond_energy_limit_v1.pdf.tsr` certifies `shear_flows_beyond_energy_limit_v1.pdf` (SHA-256 `daff718a5c4029b8613d82e4208d728381cb375dd70b4ace356358a3b68f1cb7`) at **`2026-12-23 00:44:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `56cf1294a00da99ca6b0bbd7b50a9fd80f8ad80fbad689d0460254c8638bf23a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 00:44 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `shear_flows_beyond_energy_limit_v1.pdf.ots` certifies `shear_flows_beyond_energy_limit_v1.pdf` (SHA-256 `daff718a5c4029b8613d82e4208d728381cb375dd70b4ace356358a3b68f1cb7`) — **Pending Bitcoin confirmation — submitted 2026-12-23 00:44 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25547910
- **GitHub:** https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25547910`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_shear_flows_beyond_energy_limit`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_shear_flows_beyond_energy_limit (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `shear_flows_beyond_energy_limit_v1.pdf` and `shear_flows_beyond_energy_limit_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
